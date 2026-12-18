import FundLemmaPlan

/-!
Proof of `FundLemmaPlan.MainTermIdentity` (node n16), unit.

Route (the n23 / n30, recursion on the largest prime):
* `V g z = 1 - Σ_{p < z} g p * V g p` (`V_rec`)
* `main f y z = 1 - Σ_{p admitted} g p * main (!f) (y/p) p` (`main_rec`)
* `failures y z (n+1) = ⋃_{p} insert p '' failures (y/p) p n` (n ≥ 1), split by the
 largest prime of the subset, so `Vn y z (n+1) = Σ_p g p * Vn (y/p) p n` (`Vn_succ`),
 and `Vn y z 1 = Σ_{p < z, ¬ p^(β+1) < y} g p * V g p` (`Vn_one`);
* induction on the number of primes below `z` (`main_identity`).
-/

namespace MTIAnth

open Finset FundLemma FundLemmaPlan
open Classical

/-! ### primes below a bound -/

theorem mem_primesLT {z : ℝ} {p : ℕ} : p ∈ primesLT z ↔ p < ⌈z⌉₊ ∧ p.Prime := by
  unfold primesLT
  rw [Finset.mem_filter, Finset.mem_range]

theorem mem_primesLT_natCast {p q : ℕ} : q ∈ primesLT (p : ℝ) ↔ q < p ∧ q.Prime := by
  rw [mem_primesLT, Nat.ceil_natCast]

theorem primesLT_sub {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) : primesLT (p : ℝ) ⊆ primesLT z := by
  intro q hq
  rw [mem_primesLT_natCast] at hq
  rw [mem_primesLT] at hp ⊢
  exact ⟨lt_trans hq.1 hp.1, hq.2⟩

theorem card_primesLT_lt {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) :
    (primesLT (p : ℝ)).card < (primesLT z).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (primesLT_sub hp)]
  exact ⟨p, hp, fun h => lt_irrefl p (mem_primesLT_natCast.mp h).1⟩

/-! ### R1: the recursion of V -/

theorem V_rec (g : ℕ → ℝ) (z : ℝ) : V g z = 1 - ∑ p ∈ primesLT z, g p * V g p := by
  unfold V
  rw [Finset.prod_one_sub_ordered]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext q
  rw [Finset.mem_filter, mem_primesLT, mem_primesLT_natCast]
  have := (mem_primesLT.mp hp).1
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨lt_trans h1 this, h2⟩, h1⟩

/-! ### the sets B: unfolding and support -/

theorem B_unfold (beta : ℝ) (f : Bool) (y z : ℝ) :
    B beta f y z = insert 1 ((admitted beta f y z).attach.biUnion fun p =>
      (B beta (!f) (y / p.1) p.1).image (p.1 * ·)) := by
  rw [B]

theorem mem_admitted {beta : ℝ} {f : Bool} {y z : ℝ} {p : ℕ} :
    p ∈ admitted beta f y z ↔ p ∈ primesLT z ∧ (f = true ∨ (p : ℝ) ^ (beta + 1) < y) := by
  unfold admitted
  rw [Finset.mem_filter]

theorem B_support (beta : ℝ) : ∀ (k : ℕ) (f : Bool) (y z : ℝ), ⌈z⌉₊ = k →
    ∀ d ∈ B beta f y z, 0 < d ∧ ∀ q ∈ d.primeFactors, q < k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f y z hk d hd
    rw [B_unfold] at hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨one_pos, by simp⟩
    · obtain ⟨⟨p, hp⟩, _, hd⟩ := Finset.mem_biUnion.mp hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      have hp1 := mem_primesLT.mp (mem_admitted.mp hp).1
      rw [hk] at hp1
      obtain ⟨he0, hef⟩ := ih p hp1.1 (!f) (y / p) p (Nat.ceil_natCast p) e he
      refine ⟨Nat.mul_pos hp1.2.pos he0, ?_⟩
      intro q hq
      rw [Nat.primeFactors_mul hp1.2.ne_zero he0.ne', Finset.mem_union, hp1.2.primeFactors,
        Finset.mem_singleton] at hq
      rcases hq with rfl | hq
      · exact hp1.1
      · exact lt_trans (hef q hq) hp1.1

/-! ### R2: the recursion of main -/

theorem mu_one : mu 1 = 1 := by simp [mu]

theorem gm_one (g : ℕ → ℝ) : gm g 1 = 1 := by simp [gm]

theorem mu_mul_prime {p e : ℕ} (hp : p.Prime) (hpe : ¬ p ∣ e) : mu (p * e) = - mu e := by
  unfold mu
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpe), ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring

theorem gm_mul_prime (g : ℕ → ℝ) {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hpe : p ∉ e.primeFactors) : gm g (p * e) = g p * gm g e := by
  unfold gm
  rw [Nat.primeFactors_mul hp.ne_zero he.ne', hp.primeFactors, ← Finset.insert_eq,
    Finset.prod_insert hpe]

theorem main_rec (beta : ℝ) (f : Bool) (g : ℕ → ℝ) (y z : ℝ) :
    main beta f g y z = 1 - ∑ p ∈ admitted beta f y z, g p * main beta (!f) g (y / p) p := by
  have hsupp : ∀ p ∈ admitted beta f y z, ∀ e ∈ B beta (!f) (y / p) p,
      0 < e ∧ ∀ q ∈ e.primeFactors, q < p := fun p _ e he =>
    B_support beta p (!f) (y / p) p (Nat.ceil_natCast p) e he
  have hprime : ∀ p ∈ admitted beta f y z, p.Prime := fun p hp =>
    (mem_primesLT.mp (mem_admitted.mp hp).1).2
  have h1 : 1 ∉ (admitted beta f y z).attach.biUnion
      (fun p => (B beta (!f) (y / p.1) p.1).image (p.1 * ·)) := by
    intro h
    obtain ⟨⟨p, hp⟩, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨e, _, he1⟩ := Finset.mem_image.mp h
    exact (hprime p hp).ne_one (Nat.eq_one_of_mul_eq_one_right he1)
  have hdisj : ((admitted beta f y z).attach : Set {x // x ∈ admitted beta f y z}).PairwiseDisjoint
      (fun p => (B beta (!f) (y / p.1) p.1).image (p.1 * ·)) := by
    intro p₁ _ p₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hd1
    obtain ⟨e₂, he₂, h⟩ := Finset.mem_image.mp hd2
    apply hne
    apply Subtype.ext
    have hp1 := hprime _ p₁.2
    have hp2 := hprime _ p₂.2
    obtain ⟨he1pos, hf1⟩ := hsupp _ p₁.2 e₁ he₁
    obtain ⟨he2pos, hf2⟩ := hsupp _ p₂.2 e₂ he₂
    have h' : p₂.1 * e₂ = p₁.1 * e₁ := h
    have a : p₁.1 ≤ p₂.1 := by
      have hdvd : p₁.1 ∣ p₂.1 * e₂ := ⟨e₁, h'⟩
      rcases (Nat.Prime.dvd_mul hp1).mp hdvd with h'' | h''
      · exact Nat.le_of_dvd hp2.pos h''
      · exact (hf2 _ (Nat.mem_primeFactors.mpr ⟨hp1, h'', he2pos.ne'⟩)).le
    have b : p₂.1 ≤ p₁.1 := by
      have hdvd : p₂.1 ∣ p₁.1 * e₁ := ⟨e₂, h'.symm⟩
      rcases (Nat.Prime.dvd_mul hp2).mp hdvd with h'' | h''
      · exact Nat.le_of_dvd hp1.pos h''
      · exact (hf1 _ (Nat.mem_primeFactors.mpr ⟨hp2, h'', he1pos.ne'⟩)).le
    omega
  unfold main
  rw [B_unfold beta f y z, Finset.sum_insert h1, Finset.sum_biUnion hdisj, mu_one, gm_one, one_mul,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_attach (admitted beta f y z)
    (fun p => ∑ d ∈ (B beta (!f) (y / p) p).image (p * ·), mu d * gm g d)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (hprime p hp).pos h),
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨he0, hef⟩ := hsupp p hp e he
  have hpe : p ∉ e.primeFactors := fun h => lt_irrefl p (hef p h)
  have hpd : ¬ p ∣ e := fun h => hpe (Nat.mem_primeFactors.mpr ⟨hprime p hp, h, he0.ne'⟩)
  rw [mu_mul_prime (hprime p hp) hpd, gm_mul_prime g (hprime p hp) he0 hpe]
  ring

/-! ### sorted subsets: the largest prime first -/

theorem ordered_insert {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) :
    ordered (insert p T) = p :: ordered T := by
  unfold ordered
  exact Finset.sort_insert _ (fun b hb => (h b hb).le) (fun hp => lt_irrefl p (h p hp))

theorem prefixProd_insert {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) (m : ℕ) :
    prefixProd (insert p T) (m + 1) = p * prefixProd T m := by
  unfold prefixProd
  rw [ordered_insert h, List.take_succ_cons, List.prod_cons, Nat.cast_mul]

theorem prefixProd_zero (T : Finset ℕ) : prefixProd T 0 = 1 := by
  simp [prefixProd]

theorem primeAt_insert_one {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) :
    primeAt (insert p T) 1 = p := by
  unfold primeAt
  rw [ordered_insert h]
  rfl

theorem primeAt_insert {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) {m : ℕ} (hm : 1 ≤ m) :
    primeAt (insert p T) (m + 1) = primeAt T m := by
  unfold primeAt
  rw [ordered_insert h]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp

theorem cut_insert {beta : ℝ} {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) {m : ℕ} (hm : 1 ≤ m) :
    cut beta (insert p T) (m + 1) = p * cut beta T m := by
  unfold cut
  rw [prefixProd_insert h, primeAt_insert h hm]
  ring

theorem cut_insert_one {beta : ℝ} {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) (hp : 0 < p) :
    cut beta (insert p T) 1 = (p : ℝ) ^ (beta + 1) := by
  unfold cut
  rw [primeAt_insert_one h, prefixProd_insert h 0, prefixProd_zero,
    Real.rpow_add_one (Nat.cast_ne_zero.mpr hp.ne')]
  ring

/-! ### failure sets split by their largest prime -/

theorem mem_failures {beta D z : ℝ} {n : ℕ} {T : Finset ℕ} :
    T ∈ failures beta D z n ↔ T ⊆ primesLT z ∧ T.card = n ∧ 0 < n ∧ D ≤ cut beta T n ∧
      ∀ m : ℕ, 0 < m → m < n → m % 2 = n % 2 → cut beta T m < D := by
  unfold failures
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  simp only [and_assoc]

theorem lt_of_mem_failures {beta y : ℝ} {p n : ℕ} {T : Finset ℕ} (hT : T ∈ failures beta y p n) :
    ∀ q ∈ T, q < p := fun q hq => (mem_primesLT_natCast.mp ((mem_failures.mp hT).1 hq)).1

theorem failures_succ (beta y z : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    failures beta y z (n + 1) =
      ((primesLT z).filter (fun p : ℕ => (n + 1) % 2 = 0 ∨ (p : ℝ) ^ (beta + 1) < y)).biUnion
        (fun p => (failures beta (y / p) p n).image (insert p)) := by
  ext T
  rw [Finset.mem_biUnion]
  constructor
  · intro hT
    obtain ⟨hsub, hcard, -, hcut, htest⟩ := mem_failures.mp hT
    have hne : T.Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    have hpT : T.max' hne ∈ T := T.max'_mem hne
    have hlt : ∀ q ∈ T.erase (T.max' hne), q < T.max' hne := fun q hq =>
      lt_of_le_of_ne (T.le_max' q (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq)
    have hTeq : T = insert (T.max' hne) (T.erase (T.max' hne)) := (Finset.insert_erase hpT).symm
    have hpz := hsub hpT
    have hpp : (T.max' hne).Prime := (mem_primesLT.mp hpz).2
    have hp0 : (0 : ℝ) < (T.max' hne : ℕ) := by exact_mod_cast hpp.pos
    refine ⟨T.max' hne, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨hpz, ?_⟩
      by_cases hpar : (n + 1) % 2 = 0
      · exact Or.inl hpar
      · right
        have := htest 1 one_pos (by omega) (by omega)
        rw [hTeq, cut_insert_one hlt hpp.pos] at this
        exact this
    · rw [Finset.mem_image]
      refine ⟨T.erase (T.max' hne), ?_, hTeq.symm⟩
      rw [mem_failures]
      refine ⟨?_, ?_, by omega, ?_, ?_⟩
      · intro q hq
        rw [mem_primesLT_natCast]
        exact ⟨hlt q hq, (mem_primesLT.mp (hsub (Finset.mem_of_mem_erase hq))).2⟩
      · rw [Finset.card_erase_of_mem hpT, hcard]
        rfl
      · rw [hTeq, cut_insert hlt hn] at hcut
        rw [div_le_iff₀' hp0]
        exact hcut
      · intro m hm0 hmn hmpar
        have := htest (m + 1) (by omega) (by omega) (by omega)
        rw [hTeq, cut_insert hlt hm0] at this
        rw [lt_div_iff₀' hp0]
        exact this
  · rintro ⟨p, hp, hT⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨hpz, hpar⟩ := hp
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hsub, hcard, -, hcut, htest⟩ := mem_failures.mp hT'
    have hlt := lt_of_mem_failures hT'
    have hpp : p.Prime := (mem_primesLT.mp hpz).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpT' : p ∉ T' := fun h => lt_irrefl p (hlt p h)
    rw [mem_failures]
    refine ⟨?_, ?_, by omega, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpz
      · exact primesLT_sub hpz (hsub hq)
    · rw [Finset.card_insert_of_notMem hpT', hcard]
    · rw [cut_insert hlt hn]
      rw [div_le_iff₀' hp0] at hcut
      exact hcut
    · intro m hm0 hmn hmpar
      rcases Nat.lt_or_ge m 2 with hm | hm
      · have hm1 : m = 1 := by omega
        subst hm1
        rw [cut_insert_one hlt hpp.pos]
        rcases hpar with h | h
        · omega
        · exact h
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [cut_insert hlt (by omega : 1 ≤ k)]
        have := htest k (by omega) (by omega) (by omega)
        rw [lt_div_iff₀' hp0] at this
        exact this

theorem term_insert (g : ℕ → ℝ) {p : ℕ} {T : Finset ℕ} (h : ∀ q ∈ T, q < p) (hT : 1 ≤ T.card) :
    term g (insert p T) = g p * term g T := by
  have hpT : p ∉ T := fun hp => lt_irrefl p (h p hp)
  unfold term
  rw [Finset.prod_insert hpT, Finset.card_insert_of_notMem hpT, primeAt_insert h hT]
  ring

theorem Vn_succ (beta : ℝ) (g : ℕ → ℝ) (y z : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Vn beta g y z (n + 1) =
      ∑ p ∈ (primesLT z).filter (fun p : ℕ => (n + 1) % 2 = 0 ∨ (p : ℝ) ^ (beta + 1) < y),
        g p * Vn beta g (y / p) p n := by
  unfold Vn
  rw [failures_succ beta y z hn, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_image, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro T hT
      rw [term_insert g (lt_of_mem_failures hT) (by rw [(mem_failures.mp hT).2.1]; exact hn)]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : p ∉ T₁ := fun h => lt_irrefl p (lt_of_mem_failures hT₁ p h)
      have h2 : p ∉ T₂ := fun h => lt_irrefl p (lt_of_mem_failures hT₂ p h)
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
      exact congrArg (fun S => S.erase p) heq
  · intro p₁ _ p₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hT1
    obtain ⟨T₂, hT₂, heq⟩ := Finset.mem_image.mp hT2
    apply hne
    have a : p₁ ∈ insert p₂ T₂ := by
      rw [heq]
      exact Finset.mem_insert_self p₁ T₁
    have b : p₂ ∈ insert p₁ T₁ := by
      rw [← heq]
      exact Finset.mem_insert_self p₂ T₂
    rcases Finset.mem_insert.mp a with a | a
    · exact a
    · rcases Finset.mem_insert.mp b with b | b
      · exact b.symm
      · have := lt_of_mem_failures hT₂ p₁ a
        have := lt_of_mem_failures hT₁ p₂ b
        omega

theorem cut_singleton {beta : ℝ} {p : ℕ} (hp : 0 < p) : cut beta {p} 1 = (p : ℝ) ^ (beta + 1) := by
  rw [← Finset.insert_empty]
  exact cut_insert_one (by simp) hp

theorem primeAt_singleton (p : ℕ) : primeAt {p} 1 = p := by
  unfold primeAt ordered
  rw [Finset.sort_singleton]
  rfl

theorem Vn_one (beta : ℝ) (g : ℕ → ℝ) (y z : ℝ) :
    Vn beta g y z 1 =
      ∑ p ∈ (primesLT z).filter (fun p : ℕ => ¬ (p : ℝ) ^ (beta + 1) < y), g p * V g p := by
  unfold Vn
  have hset : failures beta y z 1 =
      ((primesLT z).filter (fun p : ℕ => ¬ (p : ℝ) ^ (beta + 1) < y)).image (fun p => {p}) := by
    ext T
    rw [mem_failures, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hcard, -, hcut, -⟩
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨p, ?_, rfl⟩
      rw [Finset.mem_filter]
      have hpz := hsub (Finset.mem_singleton_self p)
      refine ⟨hpz, ?_⟩
      rw [cut_singleton (mem_primesLT.mp hpz).2.pos] at hcut
      exact not_lt.mpr hcut
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      refine ⟨Finset.singleton_subset_iff.mpr hp.1, Finset.card_singleton p, one_pos, ?_,
        fun m h1 h2 _ => by omega⟩
      rw [cut_singleton (mem_primesLT.mp hp.1).2.pos]
      exact not_lt.mp hp.2
  rw [hset, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  apply Finset.sum_congr rfl
  intro p _
  unfold term
  rw [Finset.prod_singleton, Finset.card_singleton, primeAt_singleton]

theorem Vn_zero (beta : ℝ) (g : ℕ → ℝ) (D z : ℝ) : Vn beta g D z 0 = 0 := by
  unfold Vn failures
  simp

/-! ### the identities by induction on the number of primes below z -/

theorem main_identity (beta : ℝ) (g : ℕ → ℝ) : ∀ N : ℕ, ∀ y z : ℝ, (primesLT z).card ≤ N →
    V g z - main beta true g y z =
        ∑ n ∈ range (N + 1), (if n % 2 = 0 then Vn beta g y z n else 0) ∧
    main beta false g y z - V g z =
        ∑ n ∈ range (N + 1), (if n % 2 = 1 then Vn beta g y z n else 0) := by
  intro N
  induction N with
  | zero =>
    intro y z hz
    have hemp : primesLT z = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hz)
    have hadm : ∀ f, admitted beta f y z = ∅ := fun f => by
      unfold admitted
      rw [hemp]
      rfl
    rw [main_rec beta true, main_rec beta false, V_rec, hadm, hadm, hemp]
    simp [Vn_zero]
  | succ N ih =>
    intro y z hz
    have hsub : ∀ p ∈ primesLT z, (primesLT (p : ℝ)).card ≤ N := fun p hp => by
      have := card_primesLT_lt hp
      omega
    constructor
    · -- lower: V - main true is the even part
      have hadm : admitted beta true y z = primesLT z := by
        unfold admitted
        exact Finset.filter_true_of_mem (fun p _ => Or.inl rfl)
      have step : ∀ p ∈ primesLT z, g p * main beta false g (y / p) p - g p * V g p =
          ∑ n ∈ range (N + 1), g p * (if n % 2 = 1 then Vn beta g (y / p) p n else 0) := by
        intro p hp
        rw [← Finset.mul_sum, ← (ih (y / p) p (hsub p hp)).2]
        ring
      have key : ∀ n ∈ range (N + 1),
          ∑ p ∈ primesLT z, g p * (if n % 2 = 1 then Vn beta g (y / p) p n else 0) =
            if (n + 1) % 2 = 0 then Vn beta g y z (n + 1) else 0 := by
        intro n _
        by_cases hpar : n % 2 = 1
        · rw [if_pos (by omega), Vn_succ beta g y z (by omega),
            Finset.filter_true_of_mem (fun p _ => Or.inl (by omega))]
          apply Finset.sum_congr rfl
          intro p _
          rw [if_pos hpar]
        · rw [if_neg (by omega)]
          apply Finset.sum_eq_zero
          intro p _
          rw [if_neg hpar, mul_zero]
      have e1 : ∑ p ∈ primesLT z, g p * main beta false g (y / p) p -
          ∑ p ∈ primesLT z, g p * V g p =
            ∑ n ∈ range (N + 1), (if (n + 1) % 2 = 0 then Vn beta g y z (n + 1) else 0) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl step, Finset.sum_comm,
          Finset.sum_congr rfl key]
      rw [Finset.sum_range_succ', main_rec beta true, V_rec, hadm, Vn_zero]
      simp only [Bool.not_true]
      rw [← e1]
      simp
    · -- upper: main false - V is the odd part
      have hadm : admitted beta false y z =
          (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y) := by
        unfold admitted
        apply Finset.filter_congr
        intro p _
        simp
      have step : ∀ p ∈ (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y),
          g p * V g p - g p * main beta true g (y / p) p =
            ∑ n ∈ range (N + 1), g p * (if n % 2 = 0 then Vn beta g (y / p) p n else 0) := by
        intro p hp
        rw [← Finset.mul_sum, ← (ih (y / p) p (hsub p (Finset.mem_filter.mp hp).1)).1]
        ring
      have key : ∀ n ∈ range (N + 1),
          ∑ p ∈ (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y),
              g p * (if n % 2 = 0 then Vn beta g (y / p) p n else 0) +
            (if n = 0 then Vn beta g y z 1 else 0) =
            if (n + 1) % 2 = 1 then Vn beta g y z (n + 1) else 0 := by
        intro n _
        by_cases h0 : n = 0
        · subst h0
          rw [if_pos rfl, if_pos (by norm_num)]
          rw [Finset.sum_eq_zero (fun p _ => by rw [if_pos rfl, Vn_zero, mul_zero]), zero_add]
        · rw [if_neg h0, add_zero]
          by_cases hpar : n % 2 = 0
          · rw [if_pos (by omega), Vn_succ beta g y z (by omega)]
            have hf : (primesLT z).filter
                (fun p : ℕ => (n + 1) % 2 = 0 ∨ (p : ℝ) ^ (beta + 1) < y) =
                (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y) := by
              apply Finset.filter_congr
              intro p _
              constructor
              · rintro (h | h)
                · omega
                · exact h
              · intro h
                exact Or.inr h
            rw [hf]
            apply Finset.sum_congr rfl
            intro p _
            rw [if_pos hpar]
          · rw [if_neg (by omega)]
            apply Finset.sum_eq_zero
            intro p _
            rw [if_neg hpar, mul_zero]
      have e1 : ∑ p ∈ (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y), g p * V g p -
          ∑ p ∈ (primesLT z).filter (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y),
            g p * main beta true g (y / p) p + Vn beta g y z 1 =
            ∑ n ∈ range (N + 1), (if (n + 1) % 2 = 1 then Vn beta g y z (n + 1) else 0) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl step, Finset.sum_comm,
          ← Finset.sum_congr rfl key, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq' (range (N + 1)) 0 (fun _ => Vn beta g y z 1)]
        simp
      have e2 := Vn_one beta g y z
      have e3 := Finset.sum_filter_add_sum_filter_not (primesLT z)
        (fun p : ℕ => (p : ℝ) ^ (beta + 1) < y) (fun p => g p * V g p)
      rw [Finset.sum_range_succ', main_rec beta false, V_rec, hadm, Vn_zero]
      simp only [Bool.not_false]
      rw [← e1]
      simp only [Nat.zero_mod, zero_ne_one, if_false, add_zero]
      linarith

/-! ### nonnegativity -/

theorem primeAt_mem_or (T : Finset ℕ) (m : ℕ) : primeAt T m ∈ T ∨ primeAt T m = 1 := by
  unfold primeAt
  by_cases h : m - 1 < (ordered T).length
  · left
    rw [List.getD_eq_getElem _ _ h]
    exact (Finset.mem_sort _).mp (List.getElem_mem h)
  · right
    exact List.getD_eq_default _ _ (not_lt.mp h)

theorem V_nonneg_of {g : ℕ → ℝ} {z x : ℝ} (hg : admissibleDensity g z)
    (hx : primesLT x ⊆ primesLT z) : 0 ≤ V g x := by
  unfold V
  apply Finset.prod_nonneg
  intro p hp
  have := (hg p (hx hp)).2
  linarith

theorem Vn_nonneg (beta D z : ℝ) (g : ℕ → ℝ) (n : ℕ) (hg : admissibleDensity g z) :
    0 ≤ Vn beta g D z n := by
  unfold Vn
  apply Finset.sum_nonneg
  intro T hT
  have hsub := (mem_failures.mp hT).1
  unfold term
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    exact (hg p (hsub hp)).1
  · apply V_nonneg_of hg
    rcases primeAt_mem_or T T.card with h | h
    · exact primesLT_sub (hsub h)
    · rw [h]
      intro q hq
      rw [mem_primesLT_natCast] at hq
      obtain ⟨h1, h2⟩ := hq
      have : q = 0 := by omega
      subst this
      exact absurd h2 Nat.not_prime_zero

/-! ### pins -/

theorem primesLT_four : primesLT (4 : ℝ) = {2, 3} := by
  ext q
  rw [mem_primesLT, show ⌈(4 : ℝ)⌉₊ = 4 by norm_num]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    interval_cases q
    · exact absurd h2 Nat.not_prime_zero
    · exact absurd h2 Nat.not_prime_one
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, Nat.prime_two⟩
    · exact ⟨by norm_num, Nat.prime_three⟩

theorem primesLT_nat2 : primesLT ((2 : ℕ) : ℝ) = ∅ := by
  ext q
  rw [mem_primesLT_natCast]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  interval_cases q
  · exact Nat.not_prime_zero h2
  · exact Nat.not_prime_one h2

theorem primesLT_nat3 : primesLT ((3 : ℕ) : ℝ) = {2} := by
  ext q
  rw [mem_primesLT_natCast, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    interval_cases q
    · exact absurd h2 Nat.not_prime_zero
    · exact absurd h2 Nat.not_prime_one
    · rfl
  · rintro rfl
    exact ⟨by norm_num, Nat.prime_two⟩

theorem V_nat2 (g : ℕ → ℝ) : V g ((2 : ℕ) : ℝ) = 1 := by
  unfold V
  rw [primesLT_nat2, Finset.prod_empty]

theorem V_nat3 (g : ℕ → ℝ) : V g ((3 : ℕ) : ℝ) = 1 - g 2 := by
  unfold V
  rw [primesLT_nat3, Finset.prod_singleton]

theorem rpow_two_three : ((2 : ℕ) : ℝ) ^ ((2 : ℝ) + 1) = 8 := by
  rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem rpow_three_three : ((3 : ℕ) : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
  rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem pin_Vn1 (g : ℕ → ℝ) : Vn 2 g 24 4 1 = g 3 * (1 - g 2) := by
  rw [Vn_one, Finset.sum_filter, primesLT_four, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3),
    if_neg (by rw [rpow_two_three]; norm_num), if_pos (by rw [rpow_three_three]; norm_num), V_nat3]
  ring

theorem pin_Vn2 (g : ℕ → ℝ) : Vn 2 g 24 4 2 = g 2 * g 3 := by
  rw [Vn_succ 2 g 24 4 (le_refl 1), Finset.filter_true_of_mem (fun p _ => Or.inl (by norm_num)),
    primesLT_four, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3), Vn_one, Vn_one, primesLT_nat2,
    Finset.filter_empty, Finset.sum_empty, primesLT_nat3, Finset.sum_filter, Finset.sum_singleton,
    if_pos (by rw [rpow_two_three]; norm_num), V_nat2]
  ring

theorem set235 : ({2, 3, 5} : Finset ℕ) = insert 5 (insert 3 {2}) := by
  decide

theorem pin_ordered : ordered {2, 3, 5} = [5, 3, 2] := by
  rw [set235, ordered_insert (by intro q hq; simp at hq; omega),
    ordered_insert (by intro q hq; simp at hq; omega)]
  unfold ordered
  rw [Finset.sort_singleton]

theorem pin_primeAt : primeAt {2, 3, 5} 2 = 3 := by
  unfold primeAt
  rw [pin_ordered]
  rfl

theorem pin_prefixProd : prefixProd {2, 3, 5} 2 = 15 := by
  unfold prefixProd
  rw [pin_ordered]
  norm_num

theorem pin_cut : cut 2 {2, 3, 5} 2 = 135 := by
  unfold cut
  rw [pin_prefixProd, pin_primeAt, Real.rpow_two]
  norm_num

/-! ### the frozen statement -/

theorem mainTermIdentity : MainTermIdentity := by
  unfold MainTermIdentity
  refine ⟨?_, ?_, ?_, ?_, ?_, pin_ordered, pin_primeAt, pin_prefixProd, pin_cut⟩
  · intro beta D z g
    have h := (main_identity beta g _ D z le_rfl).1
    rw [Finset.sum_filter]
    linarith
  · intro beta D z g
    have h := (main_identity beta g _ D z le_rfl).2
    rw [Finset.sum_filter]
    linarith
  · intro beta D z g n hg
    exact Vn_nonneg beta D z g n hg
  · intro beta D z g
    exact Vn_zero beta g D z
  · intro g
    exact ⟨pin_Vn2 g, pin_Vn1 g⟩

end MTIAnth
