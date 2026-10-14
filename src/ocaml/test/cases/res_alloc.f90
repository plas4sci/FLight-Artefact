program res_alloc
    implicit none

contains
    function p(x)
        integer, intent(in) :: x
        integer, allocatable :: p(:)
    end function p
end program res_alloc