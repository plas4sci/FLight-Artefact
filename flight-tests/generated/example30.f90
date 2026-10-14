  program example30
    implicit none
    integer :: var0(19)
    integer :: var1 = -11
    integer :: var2(11)
    character :: var3(14)
    integer :: var4(2)
    character :: var5 = '['
    var0(5) = 0
    var0(15) = 0
    var0(11) = 23
    var4(1) = var1
    var5 = 'c'
    write (*, *) var5
    var5 = 'F'
    var1 = var0(5)
    do var1 = var1, (var1 + 9)
    end do
    write (*, *) var1
    do var1 = var1, (var1 + 9)
      var5 = 'Z'
    end do
    if ((3 < (var0(5)))) then
      var1 = var2(9)
      var5 = 'l'
    end if
    if (((-7) > (var0(15)))) then
    end if
    write (*, *) var1
    write (*, *) var5

    contains

    integer function fun0(var0, var1, var2, var3, var4, var5)
      logical, intent(inout) :: var0
      character, intent(inout) :: var1
      integer, intent(inout) :: var2
      character, intent(out) :: var3
      integer, intent(inout) :: var4
      character, intent(inout) :: var5
      integer :: var6
      integer :: var9
      var5 = '6'
      write (*, *) var4
      do var4 = 7, (7 + 3)
        if (.false.) then
          exit
          if (.true.) then
            var1 = '_'
            var5 = 'O'
          end if
          var1 = 'R'
        end if
        write (*, *) var2
        var1 = '9'
      end do
      if (.false.) then
      end if
      var0 = .not. .false.
      do var2 = var2, (var2 + 7)
      end do
      var2 = -16
      if (var0) then
        if (.true.) then
          var4 = (var4 + (-1))
          do var4 = 3, (3 + 6)
            var3 = '{'
            var2 = - ((((0 - 0)) / 1))
          end do
          if (.true.) then
            var4 = - 1
            var3 = 'q'
            var2 = 1
          end if
        end if
        var3 = var5
      end if
      var1 = 'b'
      var2 = - 1
      var2 = -27
      if (.true.) then
        if (.false.) then
          if (.not. (((-2) > (-2)))) then
            var4 = -2
            var0 = .true.
            var4 = var4
          end if
        end if
        if (.true.) then
          if (.true.) then
            var3 = '\"'
            var5 = '4'
            var2 = - (-2)
          end if
          write (*, *) var0
        end if
      end if
      var3 = 'h'
      if ((9 < (- var6))) then
        write (*, *) var4
        var3 = 'z'
      end if
      write (*, *) var1
      do var9 = var4, (var4 + 3)
        do var4 = -1, ((-1) + 3)
          var5 = 'N'
          var6 = 5
          if (.false.) then
            var6 = -2
            cycle
          end if
        end do
        do var4 = var9, (var9 + 2)
        end do
      end do
      var4 = - (- (-3))
      var5 = 'r'
      do var2 = 34, (34 + 0)
        var1 = '}'
      end do
      fun0 = 5
    end function fun0

    integer function fun1(var0, var1, var2, var3, var4)
      character, intent(out) :: var0
      logical, intent(out) :: var1
      character, intent(out) :: var2
      logical, intent(in) :: var3
      character, intent(out) :: var4
      integer :: var5
      integer :: var6
      integer :: var8
      integer :: var9
      integer :: var10
      integer :: var11
      integer :: var12
      integer :: var15
      integer :: var16
      integer :: var14
      var2 = 'P'
      write (*, *) var3
      if (.true.) then
        var2 = 'i'
        if (.true.) then
          var1 = var3
        end if
        if ((3 <= ((4 + 0)))) then
          var2 = 'Y'
        end if
      end if
      if (.false.) then
        var0 = 'M'
        if (.true.) then
          var0 = 'A'
          var1 = .not. (.not. (.not. (.not. .true.)))
        end if
      end if
      var0 = 'x'
      if (.false.) then
        var2 = '['
      end if
      if ((var3 .neqv. (.not. var3))) then
        var2 = '~'
      end if
      var2 = 'e'
      var0 = '$'
      var0 = 'v'
      var4 = 'w'
      do var5 = var5, (var5 + 4)
        var1 = .true.
        if (.false.) then
          if (.false.) then
            exit
            var1 = .true.
            var2 = '@'
          end if
        end if
      end do
      var6 = fun0(var1, var4, var5, var4, var5, var4)
      var5 = var6
      if (.not. (.not. (.not. (.not. .true.)))) then
      end if
      var10 = fun0(var1, var0, var5, var2, var5, var4)
      var1 = (.true. .and. ((.false. .and. .true.)))
      var4 = '9'
      var5 = 17
      var2 = ';'
      var11 = fun0(var1, var4, var10, var2, var8, var0)
      var1 = .true.
      if ((.false. .and. .true.)) then
        var5 = -12
      end if
      write (*, *) var5
      var16 = - (- var12)
      var2 = '>'
      var1 = .false.
      var14 = fun0(var1, var0, var15, var2, var12, var2)
      fun1 = - var14
    end function fun1

    subroutine sub0(var0, var1, var2)
      logical, intent(out) :: var0
      character, intent(in) :: var1
      integer, intent(out) :: var2
      var0 = ((.not. .false.) .neqv. .false.)
      var2 = 1
    end subroutine sub0
  end program example30
