  program example9
    implicit none
    character :: var0 = '`'
    integer :: var1 = 0
    if (.true.) then
    end if
    var0 = 'l'
    var0 = '9'
    do var1 = var1, (var1 + 1)
      var0 = 'm'
    end do
    var0 = 'l'
    if (.true.) then
      var1 = -4
      var0 = 'D'
      do var1 = 23, (23 + 5)
        if (.true.) then
        end if
      end do
    end if
    write (*, *) var0

    contains

    subroutine sub0
    end subroutine sub0
  end program example9
