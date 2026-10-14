  program example14
    implicit none
    integer :: var0 = 9
    integer, pointer :: var1
    integer :: var2
    integer :: var3
    var0 = - (-2)
    var0 = 3
    do var0 = 46, (46 + 2)
      do var2 = 32, (32 + 3)
      end do
    end do
    if (.false.) then
      call sub0 ()
      var0 = -1
      if (.true.) then
      end if
    end if
    write (*, *) var2
    if (.not. .true.) then
      var0 = -2
      call sub0 ()
    end if
    var3 = mod((0 * 0), -3)
    var0 = ((-3) + (- var3))
    var3 = -2
    if (.false.) then
      var0 = 4
    end if
    var3 = - (- 3)
    var2 = - var3
    if (.false.) then
      call sub0 ()
      write (*, *) var2
      var3 = var3
    end if
    write (*, *) var0

    contains

    subroutine sub0
    end subroutine sub0
  end program example14
