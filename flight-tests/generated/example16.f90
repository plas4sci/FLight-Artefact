  program example16
    implicit none
    character :: var0 = '?'
    integer :: var1(7)
    character :: var2(12)
    integer :: var3
    integer :: var4
    integer :: var6
    var1(2) = 0
    var1(4) = 0
    var1(7) = 0
    var2(6) = ' '
    var2(12) = ' '
    if (.not. .false.) then
      var0 = ')'
      var1(6) = var1(7)
    end if
    var0 = 'v'
    var2(8) = var0
    var0 = var2(12)
    var2(5) = '\'
    var0 = 'a'
    if (.true.) then
      do var3 = -42, ((-42) + 1)
        do var4 = var3, (var3 + 10)
          var0 = '4'
          var0 = '<'
        end do
      end do
      if (.true.) then
        var0 = 'Y'
        var4 = 4
        var0 = var2(6)
      end if
      var4 = 6
    end if
    var1(7) = -1
    var1(4) = - (var1(4))
    if (((.not. (.not. .true.)) .eqv. (((-3) >= (- var3))))) then
    end if
    if (.false.) then
      var1(3) = var3
      if (.true.) then
        do var3 = var4, (var4 + 1)
        end do
        if (.true.) then
        end if
        var4 = ((- (- var3)) / (-2))
      end if
      if (((- (var1(7))) /= (var1(6)))) then
        var2(1) = 'D'
      end if
    end if
    do var3 = 19, (19 + 4)
    end do
    var4 = var1(6)
    do var4 = var4, (var4 + 9)
      if (.not. (.not. .true.)) then
        var3 = - 2
      end if
      var6 = abs(var1(4))
      var3 = ((var1(7)) / (-1))
      var6 = var1(2)
    end do
    do var4 = var3, (var3 + 9)
      var3 = ((var1(7)) * 4)
    end do
    write (*, *) var0

    contains

    integer function fun0(var0, var1)
      integer, intent(in) :: var0
      logical, intent(out) :: var1
      integer :: var2
      var1 = ((((-3) * (-4))) < (-8))
      var1 = .true.
      if (.true.) then
      end if
      if (.true.) then
        do var2 = 12, (12 + 10)
        end do
        var1 = .true.
      end if
      var1 = .not. (((- (- 1)) <= ((0 - (-2)))))
      var2 = -1
      var1 = .true.
      fun0 = -13
    end function fun0
  end program example16
