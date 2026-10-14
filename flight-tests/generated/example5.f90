  program example5
    implicit none
    logical :: var0(14)
    integer :: var1
    integer :: var2 = 0
    logical :: var5
    logical :: var4
    if (.not. ((((1 == var2)) .neqv. .false.))) then
    end if
    if (.false.) then
      if ((((0 > var2)) .and. var4)) then
      end if
      var2 = -2
    end if

    contains

    logical function fun0()
      fun0 = .true.
    end function fun0
  end program example5
