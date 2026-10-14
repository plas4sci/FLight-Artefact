  program example1
    implicit none
    integer :: var0 = 0
    write (*, *) var0

    contains

    subroutine sub0(var0)
      character, intent(in) :: var0
      if (.false.) then
      end if
    end subroutine sub0
  end program example1
