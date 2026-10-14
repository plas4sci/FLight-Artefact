  program example25
    implicit none
    character :: var0(7)
    character, pointer :: var1
    logical :: var2 = .false.
    logical :: var3 = .false.
    integer :: var4(20)
    integer :: var5
    integer :: var6 = 0
    var4(1) = 0
    var4(5) = 0
    var4(16) = 0
    var4(19) = 0
    var3 = ((((-5) /= (-6))) .neqv. .false.)
    var4(17) = var4(16)
    call sub0 ()
    var3 = .false.
    var3 = .true.
    var2 = .false.
    if (.true.) then
      var3 = ((var4(5)) > (-1))
      if (.false.) then
        var2 = (.false. .neqv. .true.)
        var2 = var2
        if (.not. var3) then
          write (*, *) var3
          call sub0 ()
          var0(7) = ')'
        end if
      end if
      do var5 = -6, ((-6) + 2)
        call sub0 ()
        if (.false.) then
          call sub0 ()
          var3 = .true.
        end if
      end do
    end if
    var5 = - (var4(1))
    if (.not. .true.) then
    end if
    var2 = .true.
    var3 = .not. .true.
    var4(15) = -13
    call sub0 ()
    do var5 = -20, ((-20) + 5)
      do var6 = var6, (var6 + 7)
        var3 = .true.
      end do
      if (.false.) then
        var6 = ((-3) - (- (- 0)))
        var0(6) = 'S'
      end if
      write (*, *) var2
    end do
    var3 = .true.
    if (var3) then
    end if
    var5 = var4(19)
    var6 = - (-6)
    var0(4) = 'i'
    write (*, *) var2
    write (*, *) var3

    contains

    subroutine sub0
    end subroutine sub0

    character function fun0(var0, var1)
      logical, intent(out) :: var0
      character, intent(inout) :: var1
      integer :: var2
      integer :: var3
      if ((3 <= (-1))) then
        var1 = '}'
        do var2 = var2, (var2 + 4)
          var1 = var1
          var0 = .false.
        end do
        do var2 = var2, (var2 + 2)
        end do
      end if
      if (.false.) then
      end if
      call sub0 ()
      write (*, *) var2
      write (*, *) var2
      var2 = -21
      var1 = '@'
      if (.true.) then
        call sub0 ()
      end if
      var2 = 21
      call sub0 ()
      var0 = .false.
      if (.false.) then
        call sub0 ()
        var2 = - (- 3)
      end if
      var0 = .false.
      var1 = 'U'
      if (.true.) then
        var1 = 't'
        var0 = .false.
        do var2 = 19, (19 + 0)
          var0 = .not. .false.
          do var3 = 2, (2 + 3)
            var0 = .false.
            var0 = (.true. .or. ((.false. .or. .true.)))
          end do
          var0 = .false.
        end do
      end if
      write (*, *) var2
      var0 = .true.
      fun0 = '{'
    end function fun0
  end program example25
