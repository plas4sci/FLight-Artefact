  program example12
    implicit none
    logical :: var0(14)
    character :: var1(12)
    var0(10) = .false.
    var0(11) = .false.
    if (var0(11)) then
      if (.true.) then
        call sub0 (.true., 1)
        if (.true.) then
        end if
        var0(10) = .false.
      end if
      var1(9) = ','
      if (.true.) then
        var1(6) = 'c'
        var0(13) = .false.
      end if
    end if
    call sub1 ()
    call sub1 ()
    call sub0 (var0(10), -3)
    var0(1) = ((-1) <= 5)
    if (.not. (var0(11))) then
      var1(2) = '\'
      var1(6) = '!'
      call sub0 (.false., ((((-1) - ((0 * 0)))) - 0))
    end if
    var1(11) = '\"'

    contains

    subroutine sub0(var0, var1)
      logical, intent(in) :: var0
      integer, intent(in) :: var1
      write (*, *) var0
      write (*, *) var1
      write (*, *) var1
      write (*, *) var0
      write (*, *) var0
      write (*, *) var1
      write (*, *) var1
      write (*, *) var1
      write (*, *) var0
      write (*, *) var0
    end subroutine sub0

    subroutine sub1
    end subroutine sub1
  end program example12
