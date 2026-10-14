  program example2
    implicit none
    integer :: var0(4)
    var0(2) = -2

    contains

    subroutine sub0(var0)
      integer, intent(in) :: var0
    end subroutine sub0
  end program example2
