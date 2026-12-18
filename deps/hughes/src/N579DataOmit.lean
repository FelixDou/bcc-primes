import N579Setup
import N579Omission
namespace EndV579
open Reg Count Dirty Engine EngineRoot Finset
set_option maxHeartbeats 200000

lemma data_omit (t : ℕ) (G : Finset (Site (data t))) (hG : IsG (setup (data t)) G)
    (Dd : ℕ) (hD : IsOmission (data t) G Dd) :
    Dd < 2 ^ (2 * (t^2+1) * (∑ i : Fin 21, ve t i) + 1) := by
  have h := @omission_upper (data t) (ve t) (data_site_upper t) G hG Dd hD
  simpa +instances only [data, bandData] using h
end EndV579
