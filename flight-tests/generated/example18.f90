  program example18
    implicit none
    logical, target :: var0 = .true.
    integer, target :: var1 = -12
    character, pointer :: var2
    logical :: var3 = .false.
    integer :: var4
    logical :: var5 = .false.
    logical :: var6
    integer :: var8
    integer :: var10
    logical :: var9 = .false.
    logical :: var11
    integer :: var13
    logical :: var12
    logical :: var14 = .false.
    logical :: var16 = .false.
    integer :: var18
    logical :: var17
    logical :: var19 = .false.
    integer :: var20
    integer :: var23
    logical :: var21
    integer :: var22
    logical :: var24
    integer :: var26
    integer :: var25
    logical :: var27
    logical :: var30
    logical :: var28
    var0 = .true.
    if (((.not. .false.) .eqv. (.not. ((var3 .neqv. var5))))) then
    end if
    var4 = 17
    var6 = fun1(var4, var0)
    var3 = var6
    write (*, *) var6
    if (.true.) then
      var8 = mod(-1, -1)
      var10 = abs(1)
      var1 = - (- (-2))
      write (*, *) var10
    end if
    var10 = var8
    if (var9) then
      var11 = fun1(var10, var6)
      var6 = var11
      var10 = -5
      do var4 = var8, (var8 + 8)
        var13 = fun0('a')
        var1 = - var8
      end do
    end if
    var12 = fun2(var5, var13)
    var8 = -5
    var9 = .false.
    if (((((.not. var14) .or. .true.)) .neqv. .true.)) then
      var17 = fun1(var18, var0)
      var19 = fun2(var9, var4)
      var20 = mod(var13, 2)
      var23 = fun0('B')
      var10 = - var20
      var21 = fun2(var0, var8)
      var12 = var21
      if (var24) then
      end if
    end if
    if (var16) then
      var9 = var21
      if (.not. (.not. .true.)) then
        var1 = 1
        if ((.true. .or. var27)) then
        end if
        var4 = - 1
      end if
    end if
    if (.true.) then
      do var26 = 7, (7 + 3)
        var3 = .false.
      end do
      var28 = fun2(var19, var1)
      var18 = 3
    end if
    var28 = var5
    write (*, *) var0
    write (*, *) var1

    contains

    integer function fun0(var0)
      character, intent(in) :: var0
      integer :: var1
      integer :: var3
      var1 = 0
      if (.false.) then
      end if
      write (*, *) var0
      do var1 = var1, (var1 + 7)
        exit
        cycle
        write (*, *) var0
      end do
      if (.true.) then
        var1 = ((((- ((0 / (-1)))) + ((1 + 1)))) + (- var1))
        var1 = - (-2)
      end if
      write (*, *) var0
      var3 = mod(4, -9)
      var1 = - (-3)
      var1 = - (- var1)
      fun0 = - (((-3) / 3))
    end function fun0

    logical function fun1(var0, var1)
      integer, intent(out) :: var0
      logical, intent(inout) :: var1
      integer :: var2
      integer :: var4
      integer :: var5
      integer :: var7
      integer :: var9
      integer :: var10
      integer :: var8
      integer :: var11
      integer :: var12
      integer :: var14
      var0 = -4
      do var0 = 31, (31 + 2)
        var2 = fun0('!')
        var4 = fun0('W')
        var5 = fun0('3')
        var1 = (.true. .neqv. var1)
        var7 = fun0('1')
        var9 = abs(0)
        var10 = fun0(':')
        var5 = - 3
      end do
      if ((((.true. .or. .true.)) .and. .true.)) then
        var4 = - (-3)
        var2 = (3 + (- var7))
      end if
      var8 = fun0('t')
      var11 = fun0('[')
      var12 = fun0('*')
      var14 = fun0(')')
      fun1 = .not. (.not. .true.)
    end function fun1

    logical function fun2(var0, var1)
      logical, intent(inout) :: var0
      integer, intent(inout) :: var1
      fun2 = var0
    end function fun2
  end program example18
