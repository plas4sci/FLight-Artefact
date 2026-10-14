  program example31
    implicit none
    integer :: var0 = 23
    integer, pointer :: var1
    logical, pointer :: var2
    character :: var3(6)
    character :: var4(15)
    character :: var5 = 'g'
    integer :: var6
    var5 = '+'
    var5 = '#'
    if (.not. .true.) then
      do var0 = var0, (var0 + 5)
        var5 = var4(14)
        do var6 = var0, (var0 + 7)
          var5 = '1'
          var5 = var4(8)
        end do
        if (.true.) then
          var3(2) = 'J'
        end if
      end do
    end if
    var3(4) = 'M'
    if (.false.) then
      var6 = -11
    end if
    write (*, *) var0
    write (*, *) var5

    contains

    character function fun0(var0, var1)
      character, intent(out) :: var0
      logical, intent(inout) :: var1
      integer :: var2
      integer :: var4
      integer :: var6
      var1 = .true.
      if (.not. .true.) then
      end if
      var0 = 'o'
      if (.true.) then
        if ((.true. .eqv. .true.)) then
        end if
        do var2 = var2, (var2 + 2)
          var0 = 'r'
          var1 = .true.
          var1 = .not. var1
        end do
        var2 = 9
      end if
      write (*, *) var2
      var4 = mod(-5, -2)
      var2 = ((-14) * 7)
      write (*, *) var1
      var0 = 'h'
      var2 = 7
      do var4 = var2, (var2 + 8)
        var2 = - 1
        var0 = 'l'
        var2 = (var2 / 5)
      end do
      var0 = '\'
      var1 = .false.
      if ((.false. .and. .false.)) then
        var1 = .false.
        if (.false.) then
          var4 = 5
          var0 = 'Q'
          var1 = .true.
        end if
      end if
      if (.true.) then
        if (.false.) then
          var1 = (var4 <= 2)
          var0 = '\'
          write (*, *) var1
        end if
        var2 = ((-8) * (((- (- (- (- (((- var4) * ((0 / 1)))))))) - var4&
     &)))
      end if
      if (.false.) then
        var0 = '('
        if (.true.) then
          var2 = -7
          var0 = 'b'
        end if
      end if
      do var4 = var2, (var2 + 8)
        var1 = .false.
      end do
      var0 = 'B'
      var4 = 26
      do var4 = -43, ((-43) + 9)
        var0 = 'C'
        var6 = mod(4, -3)
        var2 = - (((-3) - 4))
        if (.not. ((2 /= (((- (-1)) - (-2)))))) then
        end if
      end do
      var4 = 19
      fun0 = 'f'
    end function fun0

    subroutine sub0(var0, var1, var2, var3, var4, var5)
      logical, intent(in) :: var0
      character, intent(inout) :: var1
      character, intent(out) :: var2
      character, intent(inout) :: var3
      integer, intent(in) :: var4
      logical, intent(in) :: var5
      integer :: var6
      if (.true.) then
        if (.false.) then
          var1 = 'S'
        end if
      end if
      var2 = 'w'
      if (var5) then
        var3 = 'x'
        var1 = 't'
        if (.false.) then
        end if
      end if
      if (.true.) then
        var1 = var1
        if (.false.) then
          var2 = '_'
          if ((((.false. .or. ((((.true. .neqv. .true.)) .or. .true.))))&
     & .eqv. ((.true. .and. .true.)))) then
            var3 = '<'
            var1 = 'C'
            var3 = '{'
          end if
        end if
      end if
      do var6 = var6, (var6 + 8)
        var3 = var1
        var2 = '='
        var1 = '`'
      end do
      var1 = 'c'
      var3 = '6'
      var3 = '#'
      var1 = 'L'
      var1 = var1
      do var6 = -44, ((-44) + 5)
      end do
      var2 = 'B'
      var6 = ((-8) * 0)
      var3 = 'v'
      var3 = '+'
      var3 = '&'
      var1 = 'v'
      var1 = '+'
      var3 = 'C'
      var2 = '['
      var6 = -5
      var3 = 'r'
      if (.not. .false.) then
        var2 = '1'
        if (((((-2) / (-3))) <= 6)) then
          var6 = (var4 + 1)
          var6 = ((-3) - (- 1))
        end if
      end if
      var6 = -29
    end subroutine sub0

    character function fun1(var0)
      logical, intent(inout) :: var0
      integer :: var1
      integer :: var2
      integer :: var4
      integer :: var6
      integer :: var5
      integer :: var7
      integer :: var10
      integer :: var9
      integer :: var11
      if (.true.) then
        do var1 = var1, (var1 + 4)
          var0 = .true.
        end do
        if (.true.) then
          var0 = .not. .true.
          if (.true.) then
            var1 = -3
            var1 = 4
            var0 = ((-1) == ((var1 + (- (- 0)))))
          end if
          var2 = mod(-1, 2)
          var1 = - ((var2 - (-1)))
        end if
      end if
      var1 = -10
      write (*, *) var1
      if (var0) then
        var1 = 15
        if (.true.) then
          var1 = -4
        end if
        if (((- (-4)) > 5)) then
          if (var0) then
          end if
          var4 = 4
          if (.not. .true.) then
            write (*, *) var4
            var1 = ((((-1) + (- 0))) - 2)
          end if
        end if
      end if
      var2 = -32
      var2 = var1
      var0 = .false.
      var4 = 22
      var1 = 33
      var1 = - (-4)
      var1 = 18
      write (*, *) var4
      write (*, *) var6
      var0 = .false.
      var5 = abs((0 - 0))
      var7 = mod(((- ((((0 * (-1))) + var5))) + (-4)), -15)
      var10 = abs(0)
      var2 = var7
      var0 = .false.
      if (var0) then
        var10 = 13
        var9 = mod(2, -3)
        var4 = - ((((((0 + ((0 - 0)))) - var4)) + 4))
        if (.not. var0) then
        end if
      end if
      var0 = .false.
      if (.false.) then
        var10 = (4 / 8)
      end if
      var0 = (((6 /= 5)) .or. .false.)
      do var1 = var1, (var1 + 4)
        var4 = -7
        var7 = 13
        var10 = -12
      end do
      do var4 = var1, (var1 + 4)
        var6 = 1
      end do
      var9 = -27
      do var4 = 37, (37 + 2)
        var2 = (((var4 * 2)) - var4)
        if ((.true. .eqv. .false.)) then
          var0 = .false.
          if ((.true. .and. var0)) then
          end if
        end if
        var9 = var4
      end do
      var7 = var1
      var11 = abs(-12)
      var6 = var11
      do var5 = var5, (var5 + 1)
        var6 = -9
      end do
      var7 = var2
      if (.not. .true.) then
        var2 = - (-7)
      end if
      fun1 = '\'
    end function fun1

    integer function fun2(var0, var1, var2, var3)
      logical, intent(inout) :: var0
      logical, intent(inout) :: var1
      integer, intent(out) :: var2
      logical, intent(out) :: var3
      var2 = -8
      do var2 = var2, (var2 + 1)
        var1 = .true.
        var0 = .false.
        var1 = .false.
      end do
      fun2 = -7
    end function fun2
  end program example31
