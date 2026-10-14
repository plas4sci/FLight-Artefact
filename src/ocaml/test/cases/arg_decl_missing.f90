program arg_decl_missing
implicit none

contains
    subroutine foo (x1, x2)
        integer, intent(in) :: x1
    end subroutine
end program