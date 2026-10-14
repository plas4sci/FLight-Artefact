  program example34
    implicit none
    character :: var0 = 'f'
    character :: var1(16)
    character :: var2(1)
    character :: var3(3)
    logical :: var4(10)
    integer :: var5(19)
    character :: var6(3)
    integer :: var7(14)
    character :: var8
    integer :: var9
    integer :: var10 = 0
    logical :: var12 = .false.
    var2(1) = ' '
    var3(1) = ' '
    var7(8) = 0
    var7(14) = 0
    var0 = 'n'
    var8 = fun1(.true., 13)
    var3(3) = var8
    var0 = 'q'
    var1(8) = 'b'
    var8 = 'z'
    write (*, *) var8
    var0 = var3(1)
    var8 = var2(1)
    do var9 = -35, ((-35) + 6)
      if (.not. (((-1) == var10))) then
        if (var12) then
        end if
        var10 = var7(8)
      end if
      var10 = var7(14)
    end do
    if (.false.) then
      var12 = var12
    end if
    write (*, *) var0

    contains

    integer function fun0(var0, var1, var2, var3, var4, var5)
      character, intent(in) :: var0
      character, intent(inout) :: var1
      logical, intent(out) :: var2
      logical, intent(inout) :: var3
      character, intent(inout) :: var4
      character, intent(in) :: var5
      var1 = '_'
      var3 = .false.
      if (.true.) then
        var3 = .false.
      end if
      var3 = .not. .false.
      var1 = 'q'
      if (.true.) then
      end if
      fun0 = - ((3 + 4))
    end function fun0

    character function fun1(var0, var1)
      logical, intent(in) :: var0
      integer, intent(in) :: var1
      integer :: var2
      integer :: var3
      integer :: var5
      integer :: var7
      integer :: var6
      integer :: var8
      write (*, *) var0
      do var2 = -43, ((-43) + 6)
        if (.false.) then
          exit
          if (((((((.not. var0) .neqv. ((0 /= 0)))) .or. .true.)) .neqv.&
     & .true.)) then
          end if
          write (*, *) var2
        end if
      end do
      var2 = 21
      var2 = -31
      do var2 = var1, (var1 + 3)
        do var3 = var2, (var2 + 5)
          cycle
        end do
        exit
      end do
      if (.not. (.not. .true.)) then
        write (*, *) var1
        write (*, *) var3
        var3 = - var3
      end if
      if (.true.) then
        var3 = 14
        write (*, *) var3
        var3 = ((- ((((((0 / 1)) - 1)) / 2))) / 3)
      end if
      write (*, *) var2
      if (var0) then
        var3 = -3
        var3 = var2
        do var2 = -18, ((-18) + 5)
          do var3 = -6, ((-6) + 7)
            write (*, *) var2
            write (*, *) var3
            write (*, *) var0
          end do
        end do
      end if
      do var2 = var2, (var2 + 0)
      end do
      var3 = - (- (- ((0 + ((((((var1 + var2)) * (-1))) / 1))))))
      var2 = 40
      write (*, *) var2
      if (.true.) then
        if (.false.) then
          var3 = 6
          if (var0) then
            var3 = 4
            var2 = 4
          end if
          if ((((.true. .neqv. ((((var1 + 0)) /= 1)))) .eqv. .true.)) th&
     &en
            var3 = -2
            var3 = -2
            var2 = 3
          end if
        end if
        var2 = -12
      end if
      var3 = -31
      var5 = mod(-1, -2)
      var7 = abs(1)
      var2 = (var2 + ((var2 - (-6))))
      if (((.not. .false.) .neqv. .false.)) then
        var2 = 11
      end if
      if (.true.) then
        if (.true.) then
          var3 = - (- (((-1) + 1)))
          var6 = mod(-4, -2)
          var3 = var6
          if (.false.) then
          end if
        end if
        if (.true.) then
          write (*, *) var1
          write (*, *) var1
        end if
      end if
      var7 = ((- (-1)) / (-14))
      do var6 = var1, (var1 + 6)
      end do
      if (.true.) then
        var7 = 16
        var8 = abs(-5)
        var2 = (5 * var8)
        var8 = -20
      end if
      write (*, *) var3
      do var3 = 2, (2 + 1)
        var7 = 14
        if (.true.) then
          do var8 = var8, (var8 + 0)
          end do
          var6 = 7
        end if
      end do
      var8 = -11
      do var2 = 34, (34 + 6)
        if (.false.) then
          if ((4 <= 3)) then
            var7 = 2
            var6 = -4
          end if
          var6 = 8
        end if
        var6 = 6
      end do
      var7 = var1
      if (.true.) then
      end if
      var5 = 27
      var6 = ((-14) * (- var2))
      write (*, *) var7
      var7 = - (-8)
      fun1 = '1'
    end function fun1

    character function fun2(var0)
      integer, intent(out) :: var0
      character :: var1
      character :: var2
      character :: var3
      character :: var4
      character :: var5
      character :: var6
      character :: var8
      character :: var9
      character :: var10
      integer :: var11
      integer :: var12
      var1 = fun1(.not. .false., 0)
      var2 = fun1((0 >= 1), -4)
      var3 = fun1(((-7) > (-3)), -6)
      var4 = fun1(.true., 0)
      var5 = fun1(((- 0) < 0), -2)
      var6 = fun1(.true., 4)
      var8 = fun1(.true., - (((-2) + 2)))
      var9 = fun1(.false., 0)
      var10 = fun1(.false., ((-2) + 2))
      var11 = abs(-1)
      var12 = abs(var11)
      var0 = ((-2) + 2)
      fun2 = var9
    end function fun2

    character function fun3(var0)
      character, intent(inout) :: var0
      character :: var1
      character :: var2
      character :: var4
      character :: var5
      integer :: var6
      character :: var7
      integer :: var9
      integer :: var10
      character :: var11
      integer :: var12
      integer :: var13
      character :: var14
      character :: var17
      character :: var18
      character :: var16
      character :: var19
      character :: var22
      character :: var23
      character :: var24
      character :: var20
      character :: var21
      integer :: var25
      character :: var26
      character :: var28
      character :: var29
      character :: var30
      character :: var27
      character :: var31
      character :: var33
      integer :: var34
      character :: var32
      character :: var35
      character :: var37
      character :: var38
      character :: var39
      character :: var40
      character :: var41
      character :: var42
      character :: var43
      character :: var45
      character :: var44
      character :: var46
      character :: var47
      character :: var48
      character :: var50
      character :: var49
      character :: var51
      var0 = '<'
      var0 = '.'
      var0 = var0
      if ((.false. .neqv. (.not. (((.not. (.not. .false.)) .and. .true.)&
     &)))) then
      end if
      var20 = fun2(var12)
      var6 = -4
      if (.false.) then
      end if
      var13 = var6
      var5 = var7
      var14 = 'T'
      if (.false.) then
        do var10 = var12, (var12 + 3)
          var24 = ','
        end do
        var16 = 'Z'
        if (.true.) then
        end if
      end if
      var0 = 'p'
      var9 = 18
      var11 = '-'
      var7 = 'S'
      var12 = -39
      var21 = fun2(var13)
      var25 = abs(2)
      var26 = fun1(.true., 1)
      var28 = fun1(.not. ((2 > var25)), 1)
      var29 = fun1(.not. ((2 > var25)), var13)
      var30 = fun2(var12)
      var27 = fun2(var13)
      var31 = fun1((2 > var25), 3)
      var12 = - 3
      var29 = '4'
      var33 = fun2(var10)
      var34 = mod(0, -1)
      var32 = fun1(.not. .false., (1 - 0))
      var35 = fun2(var10)
      var13 = ((-9) * (((((-3) + 0)) * (- (((- 0) / (-1)))))))
      var30 = '\'
      var24 = 'N'
      if (((.not. (((- 9) /= 4))) .neqv. .true.)) then
        var38 = fun2(var6)
        var39 = fun1(.true., 0)
        var40 = fun1(.true., var6)
        var41 = fun2(var34)
        var42 = fun1(.false., 0)
        var43 = fun1(.not. .false., - 0)
        var45 = fun1(.true., 0)
        var44 = fun1(.true., - (- (- ((0 / 1)))))
        var46 = fun2(var10)
        var23 = var44
        var10 = var10
        if (.not. (((-1) > 1))) then
          var50 = fun1(.false., 0)
          var34 = - (- (-1))
          var18 = 'i'
          if (.true.) then
            var20 = '\'
            var5 = 'm'
          end if
        end if
      end if
      var49 = fun2(var25)
      var29 = var49
      write (*, *) var19
      do var25 = 26, (26 + 8)
        exit
      end do
      var51 = fun2(var10)
      var21 = var51
      fun3 = var28
    end function fun3

    logical function fun4(var0, var1)
      integer, intent(inout) :: var0
      integer, intent(in) :: var1
      character :: var3
      character :: var5
      integer :: var6
      character :: var7
      character :: var8
      character :: var9
      character :: var10
      integer :: var11
      character :: var13
      character :: var14
      character :: var15
      character :: var16
      integer :: var17
      character :: var18
      var0 = -8
      var0 = var1
      if (.true.) then
        var3 = fun2(var0)
        var0 = (((var1 + (- (((((- 0) * 0)) + 0))))) - (- 0))
        if (.true.) then
        end if
      end if
      var0 = -40
      if (.true.) then
        do var0 = 24, (24 + 6)
          var3 = 'b'
          var3 = 'W'
        end do
        write (*, *) var1
      end if
      var5 = fun3(var3)
      var6 = abs(- (((-1) - 0)))
      var0 = - (((-6) * (-10)))
      if ((5 /= (-10))) then
      end if
      do var6 = var6, (var6 + 2)
        var5 = 'K'
        cycle
        if (.false.) then
          var3 = 'f'
          if (.true.) then
            var8 = fun3(var3)
            var3 = var8
            var7 = 'c'
            var8 = 'j'
          end if
          var5 = 'd'
        end if
      end do
      var3 = '/'
      write (*, *) var6
      var6 = -19
      write (*, *) var6
      var3 = '\'
      write (*, *) var7
      var3 = 'e'
      var8 = '|'
      var3 = '\'
      var9 = fun3(var7)
      var10 = fun1(.true., -2)
      var11 = mod(var0, -14)
      var13 = fun2(var6)
      var14 = fun2(var11)
      var15 = fun1(.not. .true., 0)
      var16 = fun2(var0)
      var17 = mod(var11, -26)
      var18 = fun3(var8)
      var0 = var17
      fun4 = .false.
    end function fun4
  end program example34
