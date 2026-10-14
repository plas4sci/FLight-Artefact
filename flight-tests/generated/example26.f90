  program example26
    implicit none
    logical :: var0(19)
    integer, target :: var1 = -23
    logical :: var2(1)
    logical :: var3(16)
    logical :: var4 = .true.
    character :: var5
    character :: var6
    character :: var8
    character :: var9 = ' '
    character :: var11
    character :: var12
    character :: var14 = ' '
    character :: var16 = ' '
    character :: var13
    character :: var15
    var2(1) = .false.
    var5 = fun0('e', var1, var4)
    var4 = .true.
    call sub1 ('a', var5, var4)
    if (.false.) then
      var5 = '|'
      if (((- ((0 * 0))) <= 1)) then
        var9 = fun0(var6, var1, var4)
        call sub0 (var1, var4, var9)
      end if
      do var1 = -11, ((-11) + 7)
        var0(15) = .false.
        var9 = 'y'
      end do
    end if
    var11 = fun0('o', var1, var4)
    var12 = fun0('G', var1, var4)
    var3(15) = .not. (var2(1))
    if ((6 < 5)) then
      var12 = 'Q'
      var11 = 'E'
      if (.false.) then
        do var1 = var1, (var1 + 9)
          var14 = 'l'
          var12 = 'j'
        end do
        var16 = fun0('H', var1, var4)
        var0(10) = (0 <= (-3))
      end if
    end if
    var4 = var2(1)
    if (.false.) then
      var16 = 'Z'
      var5 = 't'
    end if
    if (.false.) then
    end if
    call sub1 ('Q', var11, var4)
    var6 = var14
    var13 = fun0('V', var1, var4)
    var12 = var13
    call sub0 (var1, var4, ' ')
    if (.true.) then
      var15 = fun0(var16, var1, var4)
      var3(15) = .false.
      write (*, *) var9
      write (*, *) var6
    end if
    write (*, *) var1
    write (*, *) var4

    contains

    character function fun0(var0, var1, var2)
      character, intent(in) :: var0
      integer, intent(inout) :: var1
      logical, intent(inout) :: var2
      integer :: var4
      if (.not. .true.) then
        if (.not. (((-1) > 3))) then
        end if
        var4 = abs(0)
        var1 = - var1
      end if
      do var1 = -24, ((-24) + 7)
        var2 = .true.
        cycle
        var4 = var1
      end do
      if (var2) then
        if (.false.) then
        end if
        var1 = (((1 + 3)) / (-6))
      end if
      var2 = .true.
      write (*, *) var2
      fun0 = '1'
    end function fun0

    subroutine sub0(var0, var1, var2)
      integer, intent(inout) :: var0
      logical, intent(inout) :: var1
      character, intent(in) :: var2
      character :: var3
      character :: var4
      integer :: var6
      character :: var7
      var6 = 0
      do var0 = var0, (var0 + 8)
        var1 = .false.
        var1 = .false.
        write (*, *) var2
      end do
      var0 = (13 * (- (-5)))
      if (.false.) then
        if (.true.) then
          if (.false.) then
            var1 = .true.
            var1 = .true.
            var6 = mod(0, -1)
            var0 = - (-1)
          end if
          if (.true.) then
            var7 = fun0('*', var0, var1)
            var0 = ((- 0) + 0)
            var3 = 'B'
          end if
          var3 = '`'
        end if
        if (.true.) then
        end if
      end if
      var0 = (11 + var6)
      write (*, *) var6
      if (var1) then
      end if
    end subroutine sub0

    subroutine sub1(var0, var1, var2)
      character, intent(in) :: var0
      character, intent(inout) :: var1
      logical, intent(inout) :: var2
      integer :: var3
      integer :: var4
      character :: var5
      if (.true.) then
        do var3 = -17, ((-17) + 1)
          if (.not. ((.false. .and. .false.))) then
            var2 = .true.
            var1 = '\"'
          end if
          var1 = ':'
          var1 = '<'
        end do
      end if
      call sub0 (var3, var2, '0')
      var2 = .false.
      var1 = 's'
      do var3 = var3, (var3 + 9)
        if (.true.) then
          if (.true.) then
          end if
          var1 = 'i'
        end if
        var1 = '#'
      end do
      if (.false.) then
        if (.false.) then
        end if
      end if
      call sub0 (var3, var2, 'Q')
      var4 = abs(var3)
      var3 = var4
      do var4 = -36, ((-36) + 5)
        write (*, *) var1
        var5 = fun0('t', var3, var2)
        var3 = - 2
        cycle
      end do
    end subroutine sub1
  end program example26
