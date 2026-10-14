  program example32
    implicit none
    integer, pointer :: var0
    integer :: var1(11)
    logical :: var2(3)
    logical :: var3(18)
    character :: var4(5)
    logical :: var5 = .true.
    write (*, *) var5
    write (*, *) var5

    contains

    subroutine sub0(var0, var1)
      logical, intent(in) :: var0
      character, intent(out) :: var1
      integer :: var2
      var1 = '4'
      do var2 = -35, ((-35) + 0)
      end do
      var1 = '~'
      if (var0) then
        var2 = -14
        var1 = 'D'
        if (var0) then
        end if
      end if
      var2 = -19
      var1 = 'N'
      var2 = var2
      if (.true.) then
      end if
      if (((.not. (.not. (((-2) < ((0 / (-1))))))) .eqv. .true.)) then
        var2 = -15
        if (.not. (.not. var0)) then
          var1 = 'U'
          do var2 = var2, (var2 + 2)
            var1 = '-'
          end do
        end if
        var1 = 'h'
      end if
      do var2 = var2, (var2 + 5)
        var1 = 'm'
      end do
      var2 = 24
      var2 = - 6
    end subroutine sub0
  end program example32
