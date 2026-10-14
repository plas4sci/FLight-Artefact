! This file contains a number of variable declarations that show
! which combinations of attributes are valid and which are not.  The
! Fortran standard does not allow for all combinations of attributes, and
! this file is used to test that the type checker correctly identifies
! invalid combinations of attributes.

program declarations
implicit none

! simple definitions
integer :: a             ! standard case
integer :: b(10)         ! standard array case
integer :: c(:)          ! cannot have a deferred shape for global var
integer :: d(10,:)       ! same reason as above

! target attribute definitions
integer, target :: e(10)        ! this is OK
integer, target :: f(:)         ! this is not OK
integer, target :: g(10,:)      ! this is not OK

! allocatable definitions
integer, allocatable :: h(10)       ! not OK, allocatable must have deferred shape
integer, allocatable :: i(:)        ! this is OK
integer, allocatable :: j(10,:)     ! not OK, see above

! pointer definitions
integer, pointer :: k(10)     ! not OK, pointer must have deferred shape
integer, pointer :: l(:)      ! OK, pointer can have deferred shape
integer, pointer :: m(10, :)  ! not OK, pointer cannot have mixed shape

! misc
integer, pointer, target :: n       ! not OK, pointer and target are mutually exclusive
integer, pointer, allocatable :: o  ! not OK, pointer and allocatable are mutually exclusive

! alloc + target
integer, allocatable, target :: p        ! this is OK
integer, allocatable, target :: q(:)     ! this is OK
integer, allocatable, target :: r(10)    ! not OK, allocatable must have deferred shape

end program