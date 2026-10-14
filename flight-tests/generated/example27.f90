  program example27
    implicit none
    character, pointer :: var0
    integer :: var1 = -16
    character :: var2(8)
    integer :: var3(9)
    character, target :: var4 = '='
    write (*, *) var1
    write (*, *) var4

    contains

    logical function fun0()
      fun0 = .true.
    end function fun0
  end program example27
