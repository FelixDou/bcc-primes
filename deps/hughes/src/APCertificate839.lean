import Mathlib
namespace ArcPointGate839.Certificate
theorem exponent_certificate (A0 E : Real) :
    10 * (A0 + 1) - (E + 13 * A0 + 10) = -(E + 3 * A0) := by ring
theorem prefactor_certificate (P Y M N : Complex) :
    P^2 * (Y*M*N)^2 = P^2 * (M*N) * (Y^2*M*N) := by ring
end ArcPointGate839.Certificate
