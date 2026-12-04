% This file is part of the ABALearn project.
% Copyright (C) 2023-2026  The ABALearn Authors
% SPDX-License-Identifier: GPL-3.0-or-later

% This program is free software: you can redistribute it and/or modify
% it under the terms of the GNU General Public License as published by
% the Free Software Foundation, either version 3 of the License, or
% (at your option) any later version.

% This program is distributed in the hope that it will be useful,
% but WITHOUT ANY WARRANTY; without even the implied warranty of
% MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
% GNU General Public License for more details.

% You should have received a copy of the GNU General Public License
% along with this program.  If not, see <https://www.gnu.org/licenses/>.

:- module(asp_engine,
    [  entails/5
    ,  extension/2
    ,  extension/3
    ,  extensions/2
    ,  extensions/3
    ,  rote_lerning_solver/7
    ,  satisfiable/1
    ]).

:- use_module(library(process)).

rote_lerning_solver(Ri,Ep0,En0,Ep,En,Ls, Cs1) :-
    asp(Ri,Ep0,En0,Ep,En,Ls, S),
    compute_as(S, Cs),
    (   Cs == none
    ->  (   abalearn_log(info,write('rote_lerning_solver result: bottom!')),
            fail
        )
    ;   filter(Cs,Cs1)
    ).

% filter(+As,-As1)
% As1 has an atom p(...) for each atom p_P(...) in As, in the same order;
% atoms whose predicate does not end in _P are dropped.
filter([],[]).
filter([A|As],As1) :-
    (   (   A =.. [P_P|Args],
            atom_concat(P,'_P',P_P)
        )
    ->  (   A1 =.. [P|Args],
            As1 = [A1|As2]
        )
    ;   As1 = As2
    ),
    filter(As,As2).

% compute_as(+Rs, -Cs)
% Computes the consequences Cs of the rules Rs, according to the learning mode:
%   brave    - Cs is the last (optimal) answer set
%   cautious - Cs is a non-empty ordered subset of the gi/1 arguments in the
%              first answer set that is not an answer set of Rs; other such
%              subsets are returned on backtracking
% Cs is none if Rs is unsatisfiable; fails if clingo stops with no answer set
% for another reason (status unknown or none, see clingo_last_answer/2).
compute_as(Rs, Cs) :-
    lopt(learning_mode(brave)),
    !,
    dump_rules(Rs),
    clingo_last_answer(E,Status),
    (   memberchk(Status,[optimum,satisfiable])
    ->  Cs = E
    ;   (   Status == unsatisfiable,
            Cs = none
        )
    ).
compute_as(Rs, Cs) :-
    lopt(learning_mode(cautious)),
    !,
    utl_rules_append(Rs,[directive(show,gi/1)], Rs1),
    dump_rules(Rs1),
    clingo_answer(E1,Status1),
    (   Status1 == satisfiable
    ->  (   dump_rules(Rs),
            clingo_all_answers(Es,Status),
            (   Status == satisfiable
            ->  (   maplist(sort,Es,Os),
                    diffall(E1,Os,Cs)
                )
            ;   (   Status == unsatisfiable,
                    Cs = none
                )
            )
        )
    ;   (   Status1 == unsatisfiable,
            Cs = none
        )
    ).

% diffall(+E,+Os, -O)
% O is a non-empty ordered subset of the arguments F of the atoms gi(F) in the
% answer set E that is not in Os (a list of ordered answer sets); other such
% subsets are returned on backtracking.
diffall(E,Os,O) :-
    gi_args(E,Fs0),
    sort(Fs0,Fs),
    ord(Fs,O),
    \+ memberchk(O,Os).

% gi_args(+As,-Fs)
% Fs are the arguments F of the atoms gi(F) in As, in the same order.
gi_args([],[]).
gi_args([A|As],Fs) :-
    (   A = gi(F)
    ->  Fs = [F|Fs1]
    ;   Fs = Fs1
    ),
    gi_args(As,Fs1).

% ord(+L,-S)
% S is a non-empty subsequence of L; all of them are returned on backtracking.
ord([H|_],[H]).
ord([_|T],S) :-
    ord(T,S).
ord([H|T],[H|S]) :-
    ord(T,S).

% clingo_answer(-E,-Status)
% First answer set of asp.clingo (no optimization), with Status:
%   satisfiable   - SATISFIABLE: E is an answer set
%   unsatisfiable - UNSATISFIABLE: there is no answer set, E is none
%   unknown       - UNKNOWN: clingo stopped because of an error (e.g. a syntax
%                   error or a missing file; see the stderr log), E is none
%   none          - no status line: clingo could not be run, E is none
clingo_answer(E,Status) :-
    clingo_run('--opt-mode=ignore -n1',first, E,Status).

% clingo_last_answer(-E,-Status)
% Last (optimal) answer set of asp.clingo, with Status:
%   optimum       - OPTIMUM FOUND: the search finished, E is optimal
%   satisfiable   - SATISFIABLE: E is the best found so far (e.g. the time
%                   limit was hit)
%   unsatisfiable - UNSATISFIABLE: there is no answer set, E is none
%   unknown       - UNKNOWN: no answer set was found before the time limit,
%                   or clingo stopped because of an error (e.g. a syntax
%                   error or a missing file; see the stderr log), E is none
%   none          - no status line: clingo could not be run, E is none
clingo_last_answer(E,Status) :-
    clingo_run('--quiet=1 --time-limit=${CLINGO_TIME_LIMIT}',last, E,Status).

% clingo_all_answers(-Es,-Status)
% All answer sets of asp.clingo (no optimization), in the order clingo prints
% them, with Status as in clingo_answer/2; Es is none if there is none.
clingo_all_answers(Es,Status) :-
    clingo_run('--opt-mode=ignore -n0',all, Rs,Status),
    (   Rs == none
    ->  Es = none
    ;   reverse(Rs,Es)
    ).

% clingo_stderr_log(-Log)
% Log is the file where clingo's error output goes; it is overwritten at each
% call, so it holds the messages of the last one, and deleted if there are
% none (see remove_empty_log/1).
clingo_stderr_log('clingo.stderr.log').

% clingo_run(+Opts,+Which, -E,-Status)
% Runs clingo on asp.clingo with the options Opts and returns the answer sets
% printed, each as a list of atoms: with Which first or last, E is the first
% or last answer set; with Which all, E is the list of all of them, the last
% one first. E is none if there is none. Status is optimum, satisfiable,
% unsatisfiable, unknown or none (see clingo_last_answer/2); a warning is
% printed if clingo stopped because of an error (see check_errors/2).
% At verbosity debugging, clingo's raw output is also saved to cc.clingo.
clingo_run(Opts,Which, E,Status) :-
    clingo_stderr_log(Log),
    format(atom(Cmd),'clingo ${ASP_INCL} asp.clingo --out-ifs=, ~w 2> ~w',[Opts,Log]),
    process_create(path(sh),['-c',Cmd],[stdout(pipe(Out)),process(Pid)]),
    open_save('cc.clingo', Save),
    call_cleanup(scan_lines(Out,Which,Save,none,none, E,Status),
                 (   close(Out),
                     process_wait(Pid,_),
                     close_save(Save)
                 )),
    check_errors(Status,Log),
    remove_empty_log(Log).

% check_errors(+Status,+Log)
% Prints a warning with clingo's error output (in Log) if clingo stopped
% because of an error: status none (clingo could not be run), or unknown with
% an error message (unknown without one means that the time limit was hit
% before any answer set was found).
check_errors(Status,Log) :-
    memberchk(Status,[unknown,none]),
    read_file_to_string(Log,Msg,[]),
    (   Status == none
    ;   sub_string(Msg,_,_,_,"*** ERROR")
    ),
    !,
    print_message(warning,format("clingo failed (status ~w), ~w:~n~s",[Status,Log,Msg])).
check_errors(_,_).

% remove_empty_log(+Log)
% Deletes Log if clingo wrote nothing to it, so that it exists only when there
% is something to look at.
remove_empty_log(Log) :-
    (   (   exists_file(Log),
            size_file(Log,0)
        )
    ->  delete_file(Log)
    ;   true
    ).

% open_save(+File, -Save)
% Save is a stream on File if verbosity is at least debugging, none otherwise.
open_save(File, Save) :-
    lopt(verbosity(V)),
    verbosity_value(debugging,D),
    V >= D,
    !,
    open(File,write,Save).
open_save(_, none).

% scan_lines(+In,+Which,+Save,+E0,+S0, -E,-S)
% Reads clingo's output line by line: E is the first or last answer set, or
% the list of all of them, the last one first (Which; none if absent), S is
% optimum, satisfiable, unsatisfiable, unknown or none (no status line).
scan_lines(In,Which,Save,E0,S0, E,S) :-
    read_line_to_string(In,L),
    (   L == end_of_file
    ->  (   E = E0,
            S = S0
        )
    ;   (   save_line(Save,L),
            scan_line(L,In,Which,Save,E0,S0, E1,S1),
            scan_lines(In,Which,Save,E1,S1, E,S)
        )
    ).

% the line after "Answer:" holds the atoms, separated by commas;
% with first, only the first answer set is kept; with last, each new one
% replaces the previous one; with all, each new one is added in front
scan_line(L,In,Which,Save,E0,S, E,S) :-
    string_concat("Answer:",_,L),
    !,
    read_line_to_string(In,AL),
    save_line(Save,AL),
    (   (   Which == first,
            E0 \== none
        )
    ->  E = E0
    ;   (   atomic_list_concat(['[',AL,']'],AS),
            term_string(A,AS),
            add_answer(Which,A,E0, E)
        )
    ).
scan_line(L,_,_,_,E,_, E,optimum) :-
    string_concat("OPTIMUM FOUND",_,L),
    !.
% each status test is on a prefix, so UNSATISFIABLE never matches SATISFIABLE
scan_line(L,_,_,_,E,_, E,unsatisfiable) :-
    string_concat("UNSATISFIABLE",_,L),
    !.
scan_line(L,_,_,_,E,_, E,satisfiable) :-
    string_concat("SATISFIABLE",_,L),
    !.
scan_line(L,_,_,_,E,_, E,unknown) :-
    string_concat("UNKNOWN",_,L),
    !.
scan_line(_,_,_,_,E,S, E,S).

% add_answer(+Which,+A,+E0, -E)
% E is E0 updated with the new answer set A
add_answer(all,A,none, [A]) :-
    !.
add_answer(all,A,E0, [A|E0]) :-
    !.
add_answer(_,A,_, A).

save_line(none,_) :-
    !.
save_line(Save,L) :-
    writeln(Save,L).

close_save(none) :-
    !.
close_save(Save) :-
    close(Save).

% -----------------------------------------------------------------------------
% entails(+R,+Ep0,+En0,+Ep,+En)
% R entails all elements in Ep and R does not entail any element of En, that is
% the ASP program built by asp/7 is:
%   brave    - satisfiable
%   cautious - unsatisfiable
% Fails if clingo stops because of an error (status unknown or none).
entails(R,Ep0,En0,Ep,En) :-
    lopt(learning_mode(Mode)),
    entails_status(Mode,Expected),
    asp(R,Ep0,En0,Ep,En,[], A),
    dump_rules(A),
    clingo_answer(_,Status),
    !,
    Status == Expected.

% entails_status(?Mode,?Status)
% Status is the clingo status that entails/5 requires in the learning Mode.
entails_status(brave,    satisfiable).
entails_status(cautious, unsatisfiable).

% -----------------------------------------------------------------------------
% extension/2
extension(ABAF, E) :-
    extension(ABAF,[], E).

% extension(+ABAF,+Ps, -E)
% E is the first extension (answer set) of ABAF, showing only the predicates
% P/N in Ps, or all the predicates if Ps is empty.
% Fails if there is none or clingo stops because of an error.
extension(ABAF,Ps, E) :-
    dump_abaf(ABAF,Ps),
    clingo_answer(E0,Status),
    !,
    Status == satisfiable,
    E = E0.

% extensions/2
extensions(ABAF, Es) :-
    extensions(ABAF,[], Es).

% extensions(+ABAF,+Ps, -Es)
% Es is the list of all the extensions (answer sets) of ABAF, showing only the
% predicates P/N in Ps, or all the predicates if Ps is empty.
% Fails if there is none or clingo stops because of an error.
extensions(ABAF,Ps, Es) :-
    dump_abaf(ABAF,Ps),
    clingo_all_answers(Es0,Status),
    !,
    Status == satisfiable,
    Es = Es0.

% dump_abaf(+ABAF,+Ps)
% Writes the ASP encoding of ABAF to asp.clingo, with a show directive for
% each P/N in Ps (if Ps is empty, all the predicates are shown).
dump_abaf(ABAF,Ps) :-
    maplist(show_directive,Ps,Sw),
    utl_rules_append(ABAF,Sw,Rs),
    asp(Rs,[],[],[],[],[], RsASP),
    dump_rules(RsASP).

show_directive(P/N, directive(show,P/N)).

% -----------------------------------------------------------------------------
% satisfiable/1
satisfiable(ABAF) :-
    extension(ABAF, _).
