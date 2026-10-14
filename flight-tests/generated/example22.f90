  program example22
    implicit none
    integer, target :: var0 = 0
    integer :: var1(14)
    logical :: var2 = .true.
    integer :: var3(8)
    logical :: var4
    logical :: var5
    logical :: var8
    var4 = fun0()
    var5 = fun0()
    var8 = fun0()
    call sub2 ('3', var0, - (- (- ((0 + var0)))))
    do var0 = -2, ((-2) + 0)
      if (.false.) then
        var5 = .true.
      end if
    end do
    var5 = .true.
    write (*, *) var0
    write (*, *) var2

    contains

    logical function fun0()
      fun0 = .not. (.not. .false.)
    end function fun0

    subroutine sub0(var0, var1)
      character, intent(in) :: var0
      integer, intent(inout) :: var1
      logical :: var2
      integer :: var3
      integer :: var4
      logical :: var7
      logical :: var6
      logical :: var8
      logical :: var9
      logical :: var10
      logical :: var12
      logical :: var11
      logical :: var13
      logical :: var15
      logical :: var14
      var6 = .false.
      var11 = .false.
      do var1 = -25, ((-25) + 3)
        write (*, *) var1
        exit
      end do
      var1 = var1
      if (.not. ((.false. .and. .true.))) then
        write (*, *) var0
        var2 = fun0()
        var3 = abs((0 / 1))
        var1 = - var3
        var4 = mod(0, -1)
        var7 = fun0()
        var2 = (.true. .neqv. ((0 /= (- var4))))
      end if
      var7 = (var7 .and. ((3 < 4)))
      if (var7) then
      end if
      var7 = .false.
      if (var6) then
        var4 = -8
        var10 = .true.
      end if
      var1 = 12
      var12 = .false.
      do var3 = -17, ((-17) + 2)
        var2 = .true.
      end do
      if ((.true. .or. var11)) then
      end if
      var14 = fun0()
      var8 = var14
      if (.true.) then
      end if
      var1 = 0
    end subroutine sub0

    subroutine sub1(var0, var1, var2, var3)
      integer, intent(in) :: var0
      integer, intent(in) :: var1
      character, intent(in) :: var2
      character, intent(out) :: var3
      integer :: var4
      var3 = 'd'
      var3 = 'L'
      var3 = '7'
      write (*, *) var2
      do var4 = var0, (var0 + 4)
        var3 = '}'
      end do
    end subroutine sub1

    subroutine sub2(var0, var1, var2)
      character, intent(in) :: var0
      integer, intent(out) :: var1
      integer, intent(in) :: var2
      logical :: var3
      integer :: var4
      logical :: var7
      logical :: var9
      logical :: var10
      logical :: var8
      logical :: var11
      logical :: var12
      logical :: var13
      logical :: var15
      logical :: var14
      logical :: var16
      logical :: var17
      logical :: var18
      logical :: var19
      if (.false.) then
      end if
      var3 = fun0()
      var4 = abs(1)
      var7 = fun0()
      var9 = fun0()
      var10 = fun0()
      var1 = - var4
      if (.false.) then
      end if
      call sub0 ('(', var4)
      var8 = fun0()
      var10 = var8
      var11 = fun0()
      var12 = fun0()
      var13 = fun0()
      call sub0 ('c', var4)
      var15 = fun0()
      var1 = ((- 1) / 1)
      var14 = fun0()
      var16 = fun0()
      var17 = fun0()
      var3 = var14
      if (.false.) then
        var11 = .true.
        var10 = var3
      end if
      write (*, *) var8
      do var4 = var4, (var4 + 9)
        var3 = .false.
        var18 = fun0()
        var3 = (0 < 0)
      end do
      var19 = fun0()
      var8 = var19
      var11 = .not. .true.
      var10 = .true.
    end subroutine sub2
  end program example22
