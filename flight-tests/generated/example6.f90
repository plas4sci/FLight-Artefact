  program example6
    implicit none
    character, target :: var0 = 'R'
    integer :: var2
    integer :: var3
    integer :: var4
    integer :: var6
    var0 = 'O'
    if (((- 1) /= (-3))) then
      var2 = -3
      do var2 = var2, (var2 + 6)
      end do
      write (*, *) var0
    end if
    if (.not. (.not. ((var2 == var2)))) then
      var0 = 'l'
      var2 = -1
    end if
    var3 = fun0('%')
    var4 = fun0('{')
    var6 = fun0('R')
    var2 = - var3
    var0 = 'i'
    write (*, *) var0

    contains

    integer function fun0(var0)
      character, intent(in) :: var0
      fun0 = -5
    end function fun0
  end program example6
