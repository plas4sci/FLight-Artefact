  program example20
    implicit none
    integer :: var0(6)
    logical :: var1(19)
    logical :: var2 = .false.
    integer :: var3 = 4
    integer :: var5
    integer :: var6 = 0
    integer :: var7
    integer :: var10
    integer :: var8
    integer :: var9
    integer :: var13
    integer :: var14
    integer :: var16
    integer :: var15
    integer :: var17
    integer :: var20
    integer :: var18
    integer :: var19
    integer :: var22
    integer :: var23
    integer :: var21
    integer :: var24
    var0(4) = 0
    var0(5) = 0
    var0(6) = 0
    var1(6) = .false.
    var1(16) = .false.
    var1(18) = .false.
    if ((var2 .neqv. (var1(18)))) then
      call sub0 ()
      call sub0 ()
    end if
    if (.not. (.not. .false.)) then
    end if
    if (.not. .false.) then
    end if
    if (var1(16)) then
      call sub0 ()
    end if
    write (*, *) var6
    var6 = var0(6)
    var7 = fun1(var6)
    var10 = fun0()
    var1(14) = .not. .true.
    call sub0 ()
    var5 = var0(5)
    var8 = fun0()
    var9 = fun0()
    var1(19) = .not. ((var2 .eqv. .true.))
    var13 = fun1(var8)
    var14 = mod(0, 1)
    var16 = mod(0, 2)
    var0(2) = ((-4) + (((var0(4)) - (((var0(4)) - 0)))))
    var15 = mod(var0(6), -8)
    var17 = abs((var9 * var10))
    var20 = fun1(var10)
    var10 = - var15
    var18 = fun1(var13)
    var19 = fun0()
    var22 = fun1(var6)
    var23 = abs(- var22)
    var0(5) = (var20 - ((((1 + var18)) + (- var19))))
    if (var1(6)) then
      var13 = var0(5)
      if (var1(4)) then
        var19 = 0
        var10 = var6
      end if
      var21 = fun0()
      var20 = var21
    end if
    var24 = abs(var22)
    var0(1) = var24
    write (*, *) var2
    write (*, *) var3

    contains

    integer function fun0()
      fun0 = (((3 * (-5))) / 5)
    end function fun0

    integer function fun1(var0)
      integer, intent(out) :: var0
      integer :: var1
      integer :: var2
      integer :: var4
      integer :: var5
      integer :: var7
      var4 = 0
      var1 = fun0()
      var0 = var1
      if (.false.) then
      end if
      if (.false.) then
        var0 = 6
        var0 = -10
        if ((((var2 + ((1 * (- 0))))) >= 3)) then
        end if
      end if
      do var1 = var4, (var4 + 3)
        var5 = fun0()
        var2 = var5
      end do
      var4 = - (-6)
      var1 = -5
      var7 = fun0()
      fun1 = - 1
    end function fun1

    subroutine sub0
    end subroutine sub0
  end program example20
