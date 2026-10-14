  program example23
    implicit none
    character, pointer :: var0
    character :: var1(9)
    character, target :: var2 = ','
    integer :: var3 = 6
    var1(8) = ' '
    do var3 = var3, (var3 + 3)
      var2 = 'A'
      var2 = 'Z'
      if (.false.) then
      end if
    end do
    var0 => var2
    var0 => var2
    var0 => var2
    var2 = 'R'
    var2 = 'H'
    write (*, *) var2
    var0 => var2
    if (.true.) then
    end if
    var0 => var2
    if (.false.) then
      var3 = 10
      do var3 = var3, (var3 + 4)
        var1(7) = '5'
      end do
      var1(7) = ' '
    end if
    var2 = 'C'
    var3 = - (- (- 1))
    var2 = 'G'
    var2 = '-'
    var0 => var2
    var1(9) = 'u'
    var0 => var2
    var2 = var1(8)
    write (*, *) var2
    write (*, *) var3

    contains

    logical function fun0(var0, var1, var2)
      logical, intent(inout) :: var0
      logical, intent(in) :: var1
      integer, intent(out) :: var2
      integer :: var4
      var0 = .true.
      if (((-2) >= (-2))) then
      end if
      var2 = ((-6) + var4)
      var2 = 9
      var0 = .false.
      var0 = .not. var0
      do var2 = -33, ((-33) + 0)
      end do
      if (.not. .false.) then
        var4 = - (-2)
        var4 = var4
      end if
      var2 = ((-12) - var4)
      fun0 = .false.
    end function fun0
  end program example23
