  program example4
    implicit none
    logical :: var0 = .true.
    var0 = .not. .false.
    var0 = .not. .true.
    var0 = .not. ((0 > 0))
    var0 = .true.
    write (*, *) var0

    contains

    subroutine sub0
    end subroutine sub0
  end program example4
