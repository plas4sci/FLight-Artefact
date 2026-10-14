  program example33
    implicit none
    integer, pointer :: var0
    logical, pointer :: var1
    integer :: var2(17)
    integer :: var3(13)
    logical :: var4(4)
    logical :: var5 = .false.
    integer :: var6(11)
    integer :: var7
    integer :: var8
    integer :: var10
    integer :: var11
    integer :: var12
    integer :: var13
    integer :: var14
    integer :: var15
    integer :: var17
    integer :: var18
    integer :: var21
    integer :: var19
    integer :: var23
    integer :: var20
    integer :: var24
    integer :: var22
    integer :: var26
    integer :: var27
    integer :: var28
    integer :: var29
    integer :: var30
    integer :: var32
    integer :: var33
    integer :: var34
    integer :: var35
    integer :: var36
    integer :: var37
    integer :: var38
    integer :: var40
    integer :: var43
    integer :: var44
    integer :: var42
    integer :: var39
    integer :: var41
    integer :: var45
    integer :: var46
    var2(2) = 0
    var3(3) = 0
    var3(8) = 0
    var3(13) = 0
    var4(1) = .false.
    var4(4) = .false.
    var6(2) = 0
    var6(4) = 0
    var6(11) = 0
    do var7 = 8, (8 + 1)
      var2(9) = ((- var7) / 9)
    end do
    var7 = var2(2)
    var8 = fun0(var7)
    var10 = fun0(var8)
    var11 = fun0(var8)
    var12 = fun0(var7)
    call sub3 (var8)
    write (*, *) var5
    var2(14) = - (-8)
    var5 = var4(4)
    var4(3) = .true.
    var13 = fun0(var10)
    var14 = fun0(var13)
    var15 = fun0(var8)
    var10 = var13
    var7 = 2
    var17 = fun0(var11)
    var18 = mod(var17, -13)
    var21 = mod(0, 1)
    call sub3 (- (var3(3)))
    var4(4) = .false.
    write (*, *) var21
    var4(4) = var4(1)
    var18 = var6(4)
    write (*, *) var11
    if (.not. (.not. (.not. (var4(4))))) then
      var10 = -4
      var6(3) = var6(11)
    end if
    var17 = -19
    var20 = fun0(var13)
    var4(2) = var5
    var24 = fun0(var20)
    call sub3 (- (- (- (- (((var3(8)) * (- 0)))))))
    do var13 = 7, (7 + 10)
    end do
    var22 = mod(var14, -33)
    var26 = fun0(var8)
    var7 = var22
    if (.not. (((-6) /= (var6(2))))) then
      write (*, *) var24
    end if
    do var22 = 29, (29 + 1)
    end do
    var26 = var6(11)
    var29 = fun0(var28)
    var30 = fun0(var24)
    var32 = fun0(var23)
    var33 = fun0(var21)
    var34 = fun0(var22)
    var35 = abs(-2)
    var3(2) = - var29
    if (var5) then
      var36 = fun0(var23)
      var3(5) = var36
    end if
    var37 = fun0(var20)
    var34 = (13 * var37)
    var38 = mod(var28, -9)
    var2(8) = var38
    if (.true.) then
      var40 = mod((((0 - 0)) * ((0 * 0))), -2)
      var43 = fun0(var15)
      var44 = fun0(var35)
      var3(7) = - 8
    end if
    var42 = fun0(var29)
    var39 = abs(- (var3(13)))
    var41 = fun0(var37)
    var30 = var39
    var45 = fun0(var39)
    var8 = var45
    do var44 = var32, (var32 + 3)
      var46 = fun0(var12)
      var18 = var46
    end do
    write (*, *) var5

    contains

    subroutine sub0(var0, var1, var2)
      logical, intent(inout) :: var0
      logical, intent(in) :: var1
      character, intent(out) :: var2
      var2 = 'W'
    end subroutine sub0

    subroutine sub1(var0, var1, var2, var3, var4, var5, var6)
      logical, intent(inout) :: var0
      character, intent(inout) :: var1
      character, intent(inout) :: var2
      integer, intent(in) :: var3
      character, intent(in) :: var4
      logical, intent(inout) :: var5
      integer, intent(in) :: var6
      integer :: var7
      integer :: var10
      integer :: var9
      integer :: var12
      integer :: var11
      integer :: var13
      integer :: var15
      do var7 = 23, (23 + 5)
        write (*, *) var0
        var0 = .false.
      end do
      var10 = mod(0, 1)
      call sub0 (var5, (((((3 - 1)) / (-4))) > ((var7 / 4))), var2)
      var1 = '3'
      call sub0 (var5, .not. .false., var2)
      var2 = 'Q'
      var2 = '\'
      var2 = '$'
      var0 = .false.
      call sub0 (var0, .false., var1)
      var10 = - 7
      call sub0 (var0, (16 < (- (-8))), var2)
      if ((.false. .neqv. (.not. .false.))) then
        call sub0 (var5, (((var5 .neqv. .false.)) .eqv. .false.), var2)
        call sub0 (var5, ((-1) > (((- ((var7 - ((0 * 0))))) - (-2)))), v&
     &ar1)
      end if
      call sub0 (var5, ((((-1) > (((-2) * ((1 * (- (- 0)))))))) .and. .t&
     &rue.), var2)
      write (*, *) var7
      var7 = 24
      var0 = var0
      var9 = mod(var10, 30)
      var7 = var9
      call sub0 (var5, ((-1) <= var9), var2)
      if (var5) then
        var2 = '2'
      end if
      var7 = -36
      call sub0 (var5, var5, var1)
      if (.false.) then
      end if
      var12 = mod(-1, -5)
      call sub0 (var0, (((0 - (-4))) <= (- (-2))), var2)
      var0 = .true.
      var11 = abs(-1)
      var13 = mod(var11, -4)
      var15 = mod(-1, 2)
      var12 = (2 * (- ((var13 / 2))))
      var10 = 21
      if (.true.) then
        write (*, *) var6
        var5 = (.true. .and. .true.)
        if (.false.) then
          do var10 = var11, (var11 + 3)
            var1 = 'E'
            var11 = 4
          end do
          write (*, *) var12
          call sub0 (var0, .false., var2)
        end if
      end if
      if (.not. .true.) then
        do var10 = var11, (var11 + 2)
          write (*, *) var6
        end do
        var12 = -11
        call sub0 (var0, .not. ((((((1 / (-1))) >= (- (-1)))) .or. .fals&
     &e.)), var2)
      end if
      call sub0 (var5, .true., var2)
      write (*, *) var2
      var0 = .false.
      var0 = .true.
      var1 = var4
      var5 = .true.
      if (.false.) then
      end if
    end subroutine sub1

    subroutine sub2(var0, var1, var2, var3, var4, var5)
      logical, intent(out) :: var0
      integer, intent(in) :: var1
      character, intent(inout) :: var2
      logical, intent(inout) :: var3
      integer, intent(out) :: var4
      character, intent(out) :: var5
      integer :: var8
      integer :: var9
      integer :: var12
      integer :: var10
      integer :: var11
      integer :: var14
      integer :: var13
      integer :: var15
      call sub0 (var3, .true., var5)
      var0 = .true.
      do var4 = var4, (var4 + 1)
      end do
      var3 = .true.
      var0 = .false.
      var4 = -4
      do var4 = 42, (42 + 4)
        var0 = .true.
        if (.false.) then
        end if
      end do
      var3 = .true.
      var8 = mod(0, -1)
      var9 = abs(var8)
      call sub0 (var3, (4 <= ((1 / 7))), var2)
      call sub1 (var0, var5, var2, -39, '8', var3, -1)
      var3 = (7 == var8)
      var12 = mod(-1, 2)
      var8 = - (- (-9))
      do var4 = 0, (0 + 6)
        var8 = 7
        do var12 = -4, ((-4) + 0)
        end do
        call sub1 (var0, var5, var5, 6, 'f', var0, 9)
      end do
      var4 = ((- 6) - 9)
      var8 = 10
      if (.false.) then
        write (*, *) var2
        if (.true.) then
        end if
      end if
      var5 = var2
      do var8 = -42, ((-42) + 9)
        if (.true.) then
        end if
        if (.true.) then
          call sub0 (var0, ((-2) <= ((0 * 1))), var5)
          if (.false.) then
            var12 = 4
          end if
        end if
      end do
      var5 = '&'
      var10 = abs(4)
      var11 = mod(var10, -7)
      call sub1 (var0, var5, var5, - var11, 'y', var0, 22)
      var12 = -32
      write (*, *) var2
      var2 = '^'
      if (.false.) then
        var11 = - 4
      end if
      do var4 = var9, (var9 + 5)
        var0 = .false.
      end do
      var11 = -20
      if (.true.) then
        var14 = mod((1 + var12), 1)
        call sub1 (var0, var2, var5, var10, '~', var3, - (- 1))
      end if
      if (.not. .true.) then
        var10 = var12
      end if
      var8 = var12
      do var14 = var14, (var14 + 2)
        var13 = abs(-2)
        var0 = (var13 < ((3 - 4)))
      end do
      var15 = abs(((- (-1)) - 0))
      var0 = .not. ((var15 < (- (((-2) * 2)))))
      do var14 = var10, (var10 + 10)
      end do
    end subroutine sub2

    subroutine sub3(var0)
      integer, intent(in) :: var0
      integer :: var1
      integer :: var3
      var1 = 0
      write (*, *) var0
      do var1 = var1, (var1 + 9)
        write (*, *) var1
        cycle
      end do
      var1 = - (-13)
      if (.false.) then
      end if
      var3 = mod(3, -6)
      var1 = (2 / 19)
      var3 = -10
      var3 = var0
      var1 = - (- (-9))
      write (*, *) var0
    end subroutine sub3

    integer function fun0(var0)
      integer, intent(inout) :: var0
      integer :: var2
      integer :: var4
      integer :: var3
      var0 = - (- (-6))
      var0 = - 7
      do var0 = -25, ((-25) + 5)
        exit
      end do
      var0 = 19
      var0 = 11
      var0 = 10
      call sub3 (((- (-4)) * (-13)))
      if ((.false. .neqv. ((var0 /= (-5))))) then
        var0 = 13
        var0 = 15
        if ((((2 * (-1))) <= (-1))) then
          var0 = var0
        end if
      end if
      var0 = - (((-6) / (-9)))
      var0 = 31
      var0 = -21
      if (.false.) then
      end if
      var0 = -26
      call sub3 (-27)
      var0 = 19
      if (.true.) then
        write (*, *) var0
        call sub3 (((-4) - 4))
      end if
      write (*, *) var0
      var0 = 3
      var0 = -33
      var2 = abs((((0 - 0)) / 2))
      var4 = abs(0)
      var0 = ((-17) - 15)
      var2 = -20
      var3 = mod(-14, -14)
      fun0 = var3
    end function fun0

    logical function fun1(var0, var1, var2, var3, var4)
      integer, intent(inout) :: var0
      character, intent(out) :: var1
      logical, intent(inout) :: var2
      integer, intent(out) :: var3
      logical, intent(in) :: var4
      integer :: var6
      integer :: var7
      integer :: var8
      integer :: var9
      integer :: var11
      var0 = 22
      var3 = 23
      var2 = .not. .true.
      write (*, *) var4
      var1 = '5'
      var3 = (((8 * 1)) / (-3))
      if (.not. (.not. var4)) then
        var7 = fun0(var0)
        var8 = fun0(var0)
        var9 = fun0(var3)
        var11 = fun0(var6)
        call sub2 (var2, var7, var1, var2, var9, var1)
      end if
      fun1 = .false.
    end function fun1
  end program example33
