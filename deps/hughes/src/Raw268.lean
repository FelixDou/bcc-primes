import Col268
import Transpose268
namespace Dirty.P268
open Reg Count

theorem rawF0 (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS) : Dirty.RawF0 := by
  intro X k ηm ψm good hη hψ St B t
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hH : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψ0
  have hc := col_bound h4 hF hS X good (kRaw X k) (ηm ^ 2 * ψm) hH
    (fun s t => raw_bound k ηm ψm hη hψ (pos s).1 (pos t).1 _ _ _)
    (fun s1 s2 t => raw_det_const X k s1 s2 t) St B t
  convert hc using 1 <;> ring

theorem rawBk0 (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS) : Dirty.RawBk0 := by
  intro X k ηm ψm good hη hψ I B s
  erw [row_as_col (setup X) good (kRaw X k) I B s]
  have hψ0 : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hH : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψ0
  have hc := col_bound h4 hF hS X good (fun a b => kRaw X k b a) (ηm ^ 2 * ψm) hH
    (fun s t => raw_bound k ηm ψm hη hψ (pos t).1 (pos s).1 _ _ _)
    (fun s1 s2 t => raw_flip_det_const X k s1 s2 t) I B s
  convert hc using 1 <;> ring
end Dirty.P268
