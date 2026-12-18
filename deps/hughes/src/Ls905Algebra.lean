import Ls905Basic

namespace Ls905

lemma expand_roots (R Y H sy sh : Real) (hR : Not (R = 0)) :
    (1/R) * (Y + 3*R*sy) * (H + 3*R*sh) =
      (1/R) * (Y*H) + 3*Y*sh + 3*H*sy + 9*R*sy*sh := by
  field_simp [hR]
  <;> ring

lemma root_certificate (R Z S : Real) :
    (Z + 3*R*S)^2 - (Z + 8*R^2)*Z =
      6*R*Z*S + R^2*Z + 9*R^2*(S^2-Z) := by
  ring

end Ls905
