program arg_param
    implicit none

contains

    subroutine foo(x)
        integer, intent(in), parameter :: x = 10
    end subroutine foo
end program arg_param 