  program example15
    implicit none
    integer :: var0(17)
    character, pointer :: var1
    character :: var2(10)
    var0(15) = 0
    var0(6) = var0(15)
    var2(2) = 'L'
    if (.true.) then
      var0(17) = -5
      var2(8) = '|'
      call sub0 ()
    end if
    call sub0 ()
    var2(8) = 'M'

    contains

    subroutine sub0
    end subroutine sub0

    logical function fun0(var0, var1, var2)
      character, intent(in) :: var0
      character, intent(inout) :: var1
      integer, intent(inout) :: var2
      integer :: var3
      if ((.false. .or. .false.)) then
      end if
      call sub0 ()
      var1 = 'u'
      var1 = 'P'
      if (.not. .false.) then
      end if
      if (.not. .true.) then
        call sub0 ()
        do var2 = 20, (20 + 9)
          do var3 = var2, (var2 + 1)
            var1 = ';'
          end do
        end do
      end if
      if (.false.) then
      end if
      fun0 = .true.
    end function fun0
  end program example15
