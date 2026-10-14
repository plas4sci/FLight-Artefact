  program example35
    implicit none
    character :: var0 = '8'
    character :: var1(16)
    character :: var2(4)
    integer, target :: var3 = 24
    integer :: var4 = -35
    integer, pointer :: var5
    integer :: var6 = -2
    character, pointer :: var7
    character :: var8 = '['
    character :: var9
    character :: var10
    character :: var12
    character :: var13
    character :: var14
    integer :: var16 = 0
    character :: var17 = ' '
    character :: var18
    character :: var19
    character :: var20
    character :: var22 = ' '
    character :: var24
    character :: var23
    character :: var25
    character :: var26
    character :: var27
    character :: var28
    character :: var30
    character :: var31
    character :: var32
    character :: var33
    character :: var34
    character :: var35
    integer :: var36
    character :: var38
    character :: var37
    character :: var39
    character :: var41
    character :: var42
    character :: var43
    character :: var44
    character :: var40
    character :: var45
    character :: var47
    character :: var48
    character :: var50
    character :: var46
    character :: var49
    integer :: var52
    character :: var53
    character :: var51
    character :: var55
    integer :: var56
    integer :: var57
    character :: var58
    character :: var60
    character :: var59
    integer :: var61
    character :: var62
    integer :: var63
    character :: var64
    character :: var65
    integer :: var66
    character :: var67
    character :: var70
    character :: var69
    character :: var68
    character :: var71
    character :: var72
    character :: var73
    character :: var74
    var1(7) = ' '
    var1(15) = ' '
    var2(1) = ' '
    var2(2) = ' '
    do var3 = 23, (23 + 9)
    end do
    var5 => var3
    var9 = fun0()
    var2(4) = var9
    var8 = '2'
    var3 = 30
    var9 = 'Y'
    if (((-4) < (((- (- (-1))) / (-2))))) then
      do var6 = var4, (var4 + 1)
        var5 => var3
        var35 = fun0()
        var36 = abs(var16)
        var38 = fun0()
        var3 = - ((var36 * var16))
      end do
      do var16 = var3, (var3 + 3)
        var37 = fun0()
        var39 = fun1(var3, var9, 4, -5, var17, (.true. .or. ((.false. .e&
     &qv. ((var16 >= 0))))), var17, .true.)
        var1(1) = var39
      end do
      var31 = var2(2)
    end if
    var41 = fun0()
    var42 = fun0()
    var43 = fun0()
    var44 = fun1(var36, var25, (0 * var3), - (-1), var27, .false., var1(&
     &15), .true.)
    var40 = fun0()
    var45 = fun0()
    var47 = fun0()
    var48 = fun0()
    var50 = fun0()
    var46 = fun0()
    var49 = fun1(var16, var38, 1, (9 - (- (-2))), var25, ((((-2) <= 0)) &
     &.and. (.not. ((.true. .eqv. .false.)))), 'c', .true.)
    var1(14) = var49
    var18 = var41
    var3 = var16
    do var4 = var4, (var4 + 1)
      do var3 = var36, (var36 + 9)
      end do
    end do
    do var4 = -6, ((-6) + 8)
      var52 = mod(0, 1)
      var53 = fun1(var36, var23, 0, 0, var20, .false., 'X', .false.)
      var51 = fun0()
      var55 = fun0()
      var56 = abs(0)
      var57 = abs(var4)
      var58 = fun1(var3, var33, var56, var57, var28, .not. .false., 'K',&
     & (.false. .eqv. .false.))
      var60 = fun0()
      var59 = fun1(var16, var25, var6, -11, var40, .true., '8', ((.not. &
     &(((((- 0) * 1)) /= (((- var52) * (((-1) * ((var36 * 0))))))))) .an&
     &d. (.not. .true.)))
      var2(4) = var59
      var61 = abs(-3)
      var62 = fun0()
      var63 = mod(var4, 1)
      var64 = fun1(var52, var14, var63, 1, var59, .false., var22, .true.&
     &)
      var65 = fun1(var57, var43, -2, - ((0 * 0)), var19, .true., var64, &
     &.false.)
      var66 = mod(2, -11)
      var67 = fun1(var66, var39, 1, - var66, var23, (.true. .eqv. .true.&
     &), '\', .true.)
      var70 = fun0()
      var69 = fun0()
      var68 = fun1(var16, var22, var61, var66, var59, .false., var1(7), &
     &((- 2) < (-4)))
      var44 = var68
    end do
    var17 = 'S'
    var2(2) = var2(1)
    var1(5) = var17
    if (.false.) then
      if (((- 0) < (- 3))) then
        if (.not. .true.) then
        end if
      end if
      do var16 = var63, (var63 + 0)
        do var56 = var4, (var4 + 10)
        end do
      end do
      var68 = var1(11)
    end if
    write (*, *) var31
    write (*, *) var0
    write (*, *) var3
    write (*, *) var4
    write (*, *) var6
    write (*, *) var8

    contains

    subroutine sub0(var0, var1, var2, var3, var4)
      logical, intent(inout) :: var0
      character, intent(in) :: var1
      logical, intent(in) :: var2
      logical, intent(inout) :: var3
      logical, intent(out) :: var4
      integer :: var5
      integer :: var6
      integer :: var7
      integer :: var9
      integer :: var10
      integer :: var11
      integer :: var12
      integer :: var13
      do var5 = var5, (var5 + 3)
      end do
      var4 = .true.
      var6 = mod(-1, -5)
      var0 = ((- (- var6)) > var5)
      if (.false.) then
        var3 = ((.not. .false.) .or. .true.)
        if (.false.) then
          var0 = .not. .false.
          var6 = 11
          var3 = .true.
        end if
        var0 = .true.
      end if
      var4 = (.false. .eqv. .false.)
      do var6 = var5, (var5 + 2)
      end do
      var4 = ((-21) >= 7)
      var4 = .false.
      var3 = ((.not. .true.) .or. (.not. (.not. var2)))
      if (var3) then
      end if
      var0 = .true.
      var7 = mod(((-4) - (((-1) - ((0 - 0))))), -3)
      var6 = (var7 - (- (- 3)))
      write (*, *) var7
      do var7 = 30, (30 + 4)
        var4 = .true.
      end do
      var4 = .false.
      var3 = .false.
      do var5 = var7, (var7 + 7)
        cycle
        var0 = .not. .true.
      end do
      if (.not. (.not. (.not. (((-2) > 0))))) then
        var3 = .true.
        var9 = abs(- (- 2))
        var7 = - ((3 + (- 2)))
        var5 = 21
      end if
      if (((-16) >= var7)) then
        var7 = -20
        if (.false.) then
          var6 = 9
        end if
      end if
      var10 = abs(9)
      var7 = var10
      do var6 = 43, (43 + 5)
        var3 = .true.
      end do
      var11 = abs(var9)
      var10 = var11
      if (.true.) then
        if (.true.) then
          if (((.not. .true.) .and. .false.)) then
          end if
          var3 = var3
        end if
        write (*, *) var2
      end if
      var10 = 12
      do var9 = 21, (21 + 8)
        do var5 = -42, ((-42) + 10)
          var4 = .false.
          var10 = -4
        end do
        var4 = .true.
        var6 = -7
      end do
      var12 = mod(-13, 32)
      var6 = var12
      var12 = (4 - var7)
      if (.true.) then
        var3 = var0
      end if
      var6 = -41
      var6 = 19
      var3 = .true.
      do var12 = var5, (var5 + 6)
        if (.false.) then
          exit
          cycle
          var11 = (2 / (-5))
        end if
        var9 = -14
        if (.not. (.not. var2)) then
          var11 = -6
        end if
      end do
      if (.not. (.not. (.not. .true.))) then
        if (var0) then
          if (.true.) then
            var4 = .false.
          end if
          var7 = 4
          if ((var3 .or. .true.)) then
            var3 = .false.
          end if
        end if
      end if
      var13 = mod(17, -18)
      var11 = var13
      write (*, *) var10
      var6 = var13
      var7 = - (- 8)
      var0 = .false.
    end subroutine sub0

    subroutine sub1(var0, var1, var2, var3, var4)
      logical, intent(inout) :: var0
      integer, intent(out) :: var1
      integer, intent(out) :: var2
      logical, intent(out) :: var3
      logical, intent(inout) :: var4
      integer :: var5
      integer :: var9
      integer :: var7
      if (var0) then
        var3 = .false.
        var5 = mod(1, -1)
        call sub0 (var0, '<', .not. (((-3) <= ((var5 / 3)))), var3, var0&
     &)
        if (.true.) then
          var0 = (((.true. .eqv. (.not. (.not. var0)))) .neqv. .true.)
          var3 = .false.
        end if
      end if
      var2 = 30
      if (.not. (.not. var4)) then
        if (.not. .false.) then
        end if
      end if
      if (.false.) then
        var1 = var5
        var3 = .true.
      end if
      write (*, *) var0
      if (var0) then
      end if
      if (.true.) then
      end if
      do var1 = 19, (19 + 7)
      end do
      do var5 = var5, (var5 + 1)
        var1 = (11 * (- 4))
        cycle
        do var1 = var5, (var5 + 5)
          call sub0 (var3, '\"', ((((((- var1) == 0)) .neqv. .false.)) .&
     &or. .false.), var3, var0)
        end do
      end do
      write (*, *) var0
      var5 = -32
      var0 = .false.
      var3 = .false.
      call sub0 (var0, '*', .true., var0, var0)
      if (.false.) then
        write (*, *) var4
        var5 = -9
      end if
      if (((.not. .true.) .and. (.not. (.not. .true.)))) then
        if (.true.) then
          call sub0 (var0, 'c', .false., var0, var0)
          write (*, *) var0
          call sub0 (var0, 'U', .false., var3, var3)
        end if
        var3 = .false.
      end if
      var7 = abs(1)
      call sub0 (var3, 'h', (var7 > (-1)), var3, var3)
      var9 = 21
      call sub0 (var0, '=', .false., var4, var3)
      var7 = - 13
    end subroutine sub1

    character function fun0()
      fun0 = 'v'
    end function fun0

    character function fun1(var0, var1, var2, var3, var4, var5, var6, va&
     &r7)
      integer, intent(out) :: var0
      character, intent(inout) :: var1
      integer, intent(in) :: var2
      integer, intent(in) :: var3
      character, intent(out) :: var4
      logical, intent(in) :: var5
      character, intent(in) :: var6
      logical, intent(in) :: var7
      character :: var8
      character :: var9
      character :: var10
      integer :: var11
      character :: var12
      character :: var13
      character :: var14
      character :: var15
      character :: var16
      integer :: var17
      character :: var19
      character :: var21
      character :: var22
      character :: var24
      character :: var23
      character :: var26
      character :: var27
      character :: var28
      character :: var29
      integer :: var31
      character :: var30
      character :: var32
      integer :: var33
      character :: var34
      character :: var35
      character :: var36
      var10 = ' '
      var11 = 0
      var17 = 0
      var8 = fun0()
      var0 = - var2
      do var0 = var2, (var2 + 6)
      end do
      var9 = fun0()
      var4 = var9
      var9 = '_'
      var9 = '='
      var9 = '@'
      var8 = 'o'
      if (.false.) then
        do var0 = 14, (14 + 10)
          var9 = '*'
          var10 = fun0()
          var4 = var10
          do var11 = var3, (var3 + 3)
            var10 = '%'
            var9 = 'd'
            var8 = '+'
          end do
        end do
        var12 = fun0()
        var9 = var12
        do var0 = 4, (4 + 8)
          if (.not. var5) then
            var10 = 'S'
            var13 = '\"'
            var14 = fun0()
            var10 = var14
          end if
          if (.true.) then
            var4 = 'v'
          end if
        end do
      end if
      if (.not. .true.) then
        var0 = -6
      end if
      if (.false.) then
        do var0 = var3, (var3 + 0)
        end do
      end if
      var11 = var11
      var8 = 'j'
      do var11 = 25, (25 + 0)
        var8 = 'u'
        if ((var17 < (- (-1)))) then
        end if
      end do
      var24 = fun0()
      var0 = - 1
      var14 = '|'
      var9 = var10
      var1 = 'h'
      var13 = 'E'
      var13 = '='
      var23 = fun0()
      var22 = var23
      var10 = 's'
      if (.false.) then
        var26 = fun0()
        var27 = fun0()
        var28 = fun0()
        var29 = fun0()
        var31 = mod(0, -1)
        var11 = ((((((-1) / 1)) + ((((((0 * 0)) * ((var17 + 0)))) / (-2)&
     &)))) + (((- 1) * var11)))
        var30 = fun0()
        var4 = var30
      end if
      var32 = fun0()
      var33 = mod(9, -7)
      var34 = fun0()
      var35 = fun0()
      var17 = var33
      if (.false.) then
        var30 = ' '
      end if
      write (*, *) var22
      var10 = '2'
      fun1 = 'N'
    end function fun1
  end program example35
