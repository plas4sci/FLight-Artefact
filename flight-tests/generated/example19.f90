  program example19
    implicit none
    integer :: var0 = 3
    logical :: var1(14)
    character :: var2(4)
    integer :: var3
    write (*, *) var0
    var3 = mod(-4, 8)
    var1(7) = ((-5) <= var3)
    if (.true.) then
    end if
    var3 = 6
    write (*, *) var0

    contains

    integer function fun0(var0, var1, var2)
      integer, intent(out) :: var0
      character, intent(out) :: var1
      integer, intent(inout) :: var2
      integer :: var3
      integer :: var4
      if (.true.) then
      end if
      var0 = -8
      var2 = ((-4) + (-1))
      do var0 = var2, (var2 + 9)
        var1 = '('
      end do
      var0 = - var2
      write (*, *) var2
      write (*, *) var2
      var1 = 'W'
      if (.false.) then
        do var2 = var2, (var2 + 4)
          do var0 = 46, (46 + 3)
            var1 = '5'
          end do
          exit
        end do
        if (.not. (.not. .true.)) then
          var1 = ')'
          var2 = (1 / (-1))
          if (.true.) then
            var0 = (((var2 / (-1))) + 0)
          end if
        end if
        var0 = var2
      end if
      var0 = 15
      if (.true.) then
        var0 = (2 * 0)
      end if
      if (.false.) then
        var0 = ((-1) - (((-1) * (- 4))))
        var3 = abs(- (-2))
        var0 = var3
        var0 = 6
      end if
      var4 = abs(0)
      var0 = (((((((((0 - 0)) * var4)) - 1)) * (- 2))) - 3)
      var1 = 'g'
      fun0 = 17
    end function fun0
  end program example19
