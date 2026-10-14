  program example7
    implicit none
    character :: var0 = '<'
    var0 = 'W'
    write (*, *) var0

    contains

    integer function fun0()
      fun0 = 7
    end function fun0
  end program example7
