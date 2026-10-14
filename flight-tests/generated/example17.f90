  program example17
    implicit none
    integer :: var0(9)
    character :: var1(5)
    logical :: var2 = .true.
    integer :: var3 = 0
    logical :: var4
    logical :: var6
    var0(4) = 0
    var0(7) = 0
    if (.true.) then
      var2 = .not. ((.true. .neqv. .true.))
    end if
    var2 = .not. var2
    do var3 = var3, (var3 + 7)
      if ((var3 > (-1))) then
        if ((.false. .and. .true.)) then
        end if
      end if
    end do
    write (*, *) var2
    write (*, *) var2
    if (((((((-1) < var3)) .or. ((((0 * 0)) > (var0(4)))))) .eqv. ((var3&
     & <= (var0(7)))))) then
    end if
    write (*, *) var2

    contains

    logical function fun0(var0, var1)
      integer, intent(in) :: var0
      integer, intent(out) :: var1
      integer :: var3
      var1 = -4
      var1 = 14
      do var1 = -50, ((-50) + 5)
        write (*, *) var1
      end do
      var1 = 1
      write (*, *) var0
      write (*, *) var0
      do var1 = -34, ((-34) + 0)
      end do
      var3 = mod(1, 2)
      fun0 = .not. (.not. .true.)
    end function fun0
  end program example17
