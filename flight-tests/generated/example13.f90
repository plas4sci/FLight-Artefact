  program example13
    implicit none
    integer :: var0 = 11
    integer :: var1(13)
    integer :: var2
    integer :: var4
    integer :: var5
    integer :: var6
    integer :: var7
    integer :: var8
    integer :: var9
    integer :: var11
    integer :: var12
    integer :: var13
    integer :: var14
    integer :: var16
    integer :: var17
    var1(2) = 0
    var1(3) = 0
    var1(8) = 0
    var1(11) = 0
    write (*, *) var0
    do var0 = var0, (var0 + 8)
      do var2 = -49, ((-49) + 6)
        var1(4) = - 1
        cycle
      end do
    end do
    if (.false.) then
    end if
    if (.true.) then
      var4 = fun0(.false.)
      var5 = fun0(.false.)
      var1(13) = - (var1(2))
      var2 = -6
      if (.true.) then
        var2 = 2
      end if
    end if
    var0 = -6
    write (*, *) var2
    do var2 = 34, (34 + 10)
    end do
    if ((.true. .neqv. .false.)) then
    end if
    var13 = fun0(.true.)
    var12 = var13
    var9 = ((((- (- 0)) * var4)) + (- 1))
    var14 = fun0(.true.)
    var16 = fun0((.true. .and. .true.))
    var17 = fun0(.false.)
    var1(2) = ((((((var1(11)) - var14)) * (var1(8)))) + (var1(3)))
    if (.false.) then
    end if
    write (*, *) var0

    contains

    subroutine sub0(var0, var1)
      integer, intent(out) :: var0
      character, intent(out) :: var1
      var1 = 'k'
    end subroutine sub0

    integer function fun0(var0)
      logical, intent(in) :: var0
      if (.true.) then
        if (var0) then
          write (*, *) var0
          write (*, *) var0
          write (*, *) var0
        end if
      end if
      write (*, *) var0
      write (*, *) var0
      write (*, *) var0
      write (*, *) var0
      write (*, *) var0
      if (.not. .false.) then
        if (.not. ((1 <= ((0 * 0))))) then
          write (*, *) var0
        end if
        write (*, *) var0
        write (*, *) var0
      end if
      write (*, *) var0
      fun0 = 6
    end function fun0
  end program example13
