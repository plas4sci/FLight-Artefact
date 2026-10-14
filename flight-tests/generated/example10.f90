  program example10
    implicit none
    character, target :: var0 = '~'
    character :: var1 = '%'
    integer :: var2 = 0
    write (*, *) var0
    var0 = ' '
    var0 = 'N'
    do var2 = var2, (var2 + 8)
      var1 = 'Q'
      var1 = '0'
      var0 = '0'
    end do
    var1 = 'W'
    do var2 = 50, (50 + 3)
    end do
    write (*, *) var0
    write (*, *) var1

    contains

    integer function fun0()
      fun0 = -7
    end function fun0
  end program example10
