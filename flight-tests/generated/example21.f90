  program example21
    implicit none
    character :: var0 = 'U'
    character :: var1(7)
    logical, target :: var2 = .false.
    logical :: var3(13)
    integer :: var4
    integer :: var5
    integer :: var6
    integer :: var7 = 0
    integer :: var8
    integer :: var11 = 0
    integer :: var10
    integer :: var12
    integer :: var13
    integer :: var15
    integer :: var16
    integer :: var18
    integer :: var19
    integer :: var17
    integer :: var22
    integer :: var24
    integer :: var21
    integer :: var25
    integer :: var26
    integer :: var27
    integer :: var28
    integer :: var29
    integer :: var30
    integer :: var33
    var1(4) = ' '
    var3(12) = .true.
    call sub0 ()
    var0 = '\'
    if (.false.) then
      var3(8) = var3(6)
      var4 = fun0(0, var0, var2)
      var5 = mod(- (- var4), -5)
      var6 = fun0(0, var0, var2)
      var7 = abs(var6)
      var8 = abs(var7)
      var11 = fun0(0, var0, var2)
      var2 = (var5 /= var8)
      var10 = fun0(var7, var0, var2)
      var3(12) = .not. ((1 <= ((0 - 0))))
    end if
    write (*, *) var7
    var12 = fun0(- var7, var0, var2)
    var13 = fun0(0, var0, var2)
    var15 = fun0(- 0, var0, var2)
    var8 = - (- (- var12))
    call sub1 (var2)
    do var5 = var7, (var7 + 4)
      if (.false.) then
        if (.not. (.not. .false.)) then
        end if
        var18 = mod(1, -2)
        var19 = mod(0, 1)
        var15 = ((- (-1)) - 1)
        write (*, *) var18
      end if
      var17 = mod(-4, 2)
      var18 = var17
      var3(7) = .true.
    end do
    var22 = mod(1, 1)
    var24 = fun0(var13, var0, var2)
    var19 = - 0
    do var7 = var11, (var11 + 4)
      var1(1) = var1(4)
      var1(3) = '<'
      do var12 = var11, (var11 + 10)
        var3(7) = .not. .true.
        var21 = abs(0)
        var3(3) = (var24 >= ((((0 - 0)) * ((0 + var12)))))
        write (*, *) var7
      end do
    end do
    var10 = -10
    call sub0 ()
    var25 = fun0(-1, var0, var2)
    var26 = mod(var25, -4)
    var27 = fun0((0 / 1), var0, var2)
    var28 = abs(0)
    var4 = (10 + 7)
    var29 = mod(var12, -1)
    var13 = var29
    var1(1) = var0
    do var28 = var24, (var24 + 7)
    end do
    var30 = fun0(-10, var0, var2)
    var1(7) = var0
    var33 = fun0(var7, var0, var2)
    var3(13) = ((((-5) < var8)) .and. (.not. (.not. .true.)))
    if (.true.) then
    end if
    call sub0 ()
    do var29 = var12, (var12 + 10)
    end do
    call sub2 ()
    write (*, *) var0
    write (*, *) var2

    contains

    subroutine sub0
    end subroutine sub0

    subroutine sub1(var0)
      logical, intent(inout) :: var0
      integer :: var1
      integer :: var2
      var0 = .false.
      do var1 = -19, ((-19) + 8)
        var0 = (4 /= 5)
        var0 = .false.
        do var2 = -28, ((-28) + 4)
        end do
      end do
      var1 = 14
      var2 = -14
      var1 = 14
      if (var0) then
        do var2 = 28, (28 + 8)
          call sub0 ()
          do var1 = var1, (var1 + 7)
          end do
        end do
        write (*, *) var1
      end if
      call sub0 ()
      if (.true.) then
        var2 = - (-3)
        var1 = 11
        if (.not. (((- (-1)) == 1))) then
          call sub0 ()
          var0 = .true.
        end if
      end if
      var0 = .not. .false.
      call sub0 ()
    end subroutine sub1

    integer function fun0(var0, var1, var2)
      integer, intent(in) :: var0
      character, intent(inout) :: var1
      logical, intent(inout) :: var2
      integer :: var3
      integer :: var4
      integer :: var7
      if (.false.) then
        do var3 = -29, ((-29) + 9)
          do var4 = 49, (49 + 9)
          end do
          write (*, *) var3
          if (.true.) then
            var2 = (((var3 / (-1))) <= 0)
          end if
        end do
      end if
      if (((- (((- (- 0)) - (- var0)))) /= (-7))) then
        call sub1 (var2)
        write (*, *) var2
      end if
      call sub1 (var2)
      var4 = - 9
      call sub1 (var2)
      if (.false.) then
        call sub1 (var2)
        if (var2) then
          if (.true.) then
            call sub0 ()
          end if
          if (.true.) then
          end if
          var2 = (var2 .neqv. var2)
        end if
      end if
      var4 = 14
      call sub1 (var2)
      call sub1 (var2)
      write (*, *) var1
      var2 = .false.
      call sub0 ()
      call sub1 (var2)
      if (.false.) then
        var1 = '9'
      end if
      var7 = mod(0, 1)
      fun0 = - (((- (-4)) / 1))
    end function fun0

    subroutine sub2
    end subroutine sub2
  end program example21
