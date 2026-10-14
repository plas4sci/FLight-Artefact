  program example11
    implicit none
    logical :: var0(19)
    logical :: var1 = .true.
    integer :: var2 = 0
    var0(1) = .false.
    do var2 = var2, (var2 + 0)
      var0(12) = .true.
      if (.true.) then
        var1 = .true.
        var1 = var0(1)
      end if
    end do
    write (*, *) var1

    contains

    subroutine sub0(var0)
      integer, intent(out) :: var0
      integer :: var1
      integer :: var2
      var1 = abs(-3)
      var0 = var1
      var1 = - (- ((0 * (-1))))
      do var0 = var0, (var0 + 6)
        var1 = -4
        var1 = 5
        var2 = mod((((0 * 1)) / 1), -4)
        var1 = var2
      end do
      if ((.true. .neqv. .true.)) then
        var0 = -1
        var2 = - 2
        var2 = 4
      end if
      if ((.true. .and. (.not. .true.))) then
        var0 = -5
        write (*, *) var1
      end if
    end subroutine sub0

    integer function fun0(var0)
      character, intent(inout) :: var0
      fun0 = 5
    end function fun0
  end program example11
