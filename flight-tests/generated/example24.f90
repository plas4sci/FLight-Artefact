  program example24
    implicit none
    integer :: var0 = 21
    character :: var1(7)
    character :: var2(14)
    logical, pointer :: var3
    integer :: var4 = 3
    character :: var5
    character :: var6
    character :: var8
    character :: var9
    character :: var10
    character :: var11
    integer :: var12
    integer :: var13
    integer :: var14
    character :: var15
    character :: var16
    var5 = fun0('x', 2)
    var6 = fun0('M', 3)
    var8 = fun0(var5, 3)
    var4 = - 3
    call sub0 (var4)
    var4 = - 6
    var5 = 'c'
    var4 = - (-4)
    write (*, *) var6
    var6 = 'v'
    var1(5) = 'K'
    call sub0 (var0)
    call sub0 (var0)
    if (.true.) then
      var4 = var0
      if (.false.) then
        var2(2) = 'o'
      end if
    end if
    call sub0 (var0)
    call sub0 (var0)
    var9 = fun0('t', 2)
    var10 = fun0('l', - 0)
    var11 = fun0('u', -1)
    var12 = abs(0)
    var13 = mod(- ((0 * var12)), -6)
    var0 = var13
    if (.false.) then
      var9 = var8
    end if
    var11 = '.'
    var1(7) = 'h'
    var14 = mod(-12, 10)
    var12 = var14
    call sub0 (var12)
    write (*, *) var14
    call sub0 (var12)
    if (.not. .true.) then
      var8 = 'W'
      call sub0 (var12)
      do var0 = var14, (var14 + 2)
      end do
    end if
    write (*, *) var0
    write (*, *) var4

    contains

    character function fun0(var0, var1)
      character, intent(in) :: var0
      integer, intent(in) :: var1
      integer :: var2
      integer :: var3
      write (*, *) var0
      write (*, *) var1
      write (*, *) var1
      if (.true.) then
        do var2 = var1, (var1 + 10)
          write (*, *) var0
        end do
        if (.not. .false.) then
          do var2 = var1, (var1 + 1)
            write (*, *) var1
            write (*, *) var0
          end do
          var2 = -3
          var2 = 4
        end if
        if (.not. (((((- 0) - var2)) > (- var1)))) then
        end if
      end if
      if (((.not. .true.) .neqv. .true.)) then
        var2 = 8
        var2 = -4
      end if
      if (.not. (.not. .false.)) then
        var2 = 9
        var2 = ((((-2) - 0)) / 5)
      end if
      if (.true.) then
        write (*, *) var1
      end if
      var2 = var1
      var2 = ((-5) - 0)
      var3 = mod(10, -15)
      var2 = var3
      var3 = - 0
      var3 = -20
      var3 = 19
      write (*, *) var1
      write (*, *) var0
      do var3 = 18, (18 + 8)
        write (*, *) var3
        var2 = - (-5)
        if (.true.) then
          if (.true.) then
            var2 = (((var3 / (-1))) * var2)
          end if
          var2 = 0
        end if
      end do
      fun0 = var0
    end function fun0

    subroutine sub0(var0)
      integer, intent(inout) :: var0
      character :: var2
      integer :: var3
      integer :: var4
      integer :: var5
      character :: var6
      character :: var8
      character :: var7
      integer :: var9
      character :: var11
      character :: var10
      character :: var12
      character :: var13
      character :: var14
      integer :: var15
      character :: var16
      character :: var17
      integer :: var18
      character :: var19
      character :: var20
      character :: var21
      character :: var22
      character :: var23
      integer :: var24
      character :: var25
      character :: var27
      character :: var28
      character :: var30
      character :: var32
      var11 = ' '
      var10 = ' '
      var20 = ' '
      write (*, *) var0
      var2 = fun0('(', -1)
      var3 = abs(- (- 0))
      var4 = abs(-2)
      var5 = abs(- (- var0))
      var6 = fun0(var2, 0)
      var0 = - var0
      var2 = 'm'
      var0 = - var5
      var6 = ':'
      var3 = 16
      var2 = '^'
      if (((.not. ((.true. .or. .false.))) .neqv. ((.false. .neqv. (.not&
     &. (.not. .true.)))))) then
        if (.true.) then
          var4 = -4
        end if
        if (.false.) then
          if (.false.) then
            var7 = fun0('A', 0)
            var5 = -1
            var9 = mod(0, -1)
            var11 = fun0('8', 0)
            var3 = ((-1) * var9)
          end if
          var8 = 'c'
          var2 = 'C'
        end if
      end if
      do var5 = -27, ((-27) + 6)
      end do
      if (.true.) then
        if (.true.) then
          do var0 = 6, (6 + 9)
            var2 = '8'
          end do
        end if
        var13 = fun0('&', -5)
        var14 = fun0('q', - 0)
        var15 = mod(- var0, -1)
        var3 = var15
      end if
      var16 = fun0('w', - 3)
      var17 = fun0('q', -5)
      var18 = abs(var5)
      var19 = fun0('<', -3)
      var9 = (((((0 * var18)) / 1)) - var3)
      if (.false.) then
        var20 = fun0(var11, 4)
        var14 = var20
        var5 = - var4
        do var9 = var9, (var9 + 3)
        end do
      end if
      var14 = '^'
      var6 = 'i'
      var16 = '\"'
      if (.not. .false.) then
        if ((.false. .or. .true.)) then
          var21 = 'd'
          var15 = var15
        end if
      end if
      var23 = fun0('f', -7)
      var21 = var23
      write (*, *) var15
      var19 = 'n'
      var8 = '='
      if (.not. .false.) then
        write (*, *) var10
      end if
      do var4 = -13, ((-13) + 7)
      end do
      write (*, *) var13
      do var9 = -23, ((-23) + 9)
        var30 = fun0(var20, var5)
        var32 = fun0(var11, var5)
        var24 = ((((((-1) + (- var9))) * 3)) - (-3))
        if (.false.) then
        end if
        var21 = 'q'
      end do
    end subroutine sub0

    subroutine sub1(var0, var1)
      logical, intent(out) :: var0
      character, intent(in) :: var1
      character :: var2
      character :: var3
      character :: var4
      character :: var5
      var0 = .false.
      if (.true.) then
        var0 = .false.
      end if
      var0 = .true.
      var0 = .true.
      write (*, *) var1
      var0 = .true.
      var2 = fun0('+', 0)
      var3 = fun0(var2, -1)
      var4 = fun0(var1, ((((-2) + (- 0))) - 1))
      var0 = .true.
      if (.true.) then
        var2 = '/'
        var3 = 'k'
      end if
      var5 = fun0(var4, 3)
      var2 = var5
      var4 = '('
      var5 = 'w'
      var2 = ')'
    end subroutine sub1
  end program example24
