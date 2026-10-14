  program example3
    implicit none
    logical :: var0 = .false.
    write (*, *) var0
    if (.false.) then
    end if
    write (*, *) var0

    contains

    logical function fun0(var0)
      character, intent(out) :: var0
      integer :: var1
      if (((-1) < 0)) then
        var0 = 'Y'
      end if
      do var1 = var1, (var1 + 9)
      end do
      if (.false.) then
        var0 = '!'
      end if
      fun0 = (.false. .or. .false.)
    end function fun0
  end program example3
