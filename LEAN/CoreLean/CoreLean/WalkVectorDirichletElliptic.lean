import CoreLean.WalkClippedVectorProfiles
import CoreLean.WalkVecKTerm
import CoreLean.WalkVFacK
import CoreLean.WalkVectorDirichletCutoff
import CoreLean.WalkVectorDirichletProjectionContribution

/-! The elliptic commutator of a retained walk cutoff. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators CompressedInverse BlockCalc SmallPlaquettes WalkCommutators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

private theorem elliptic_plaquette_near (T : SeqDom)
    {μ ν k : Fin 4} {y x : Site (SequenceAverages.N0 T)} (h : Contains μ ν y k x) :
    Blocks.dinf y x ≤ 1 ∧ Blocks.dinf (y + unit _ μ) x ≤ 2 ∧
      Blocks.dinf (y + unit _ ν) x ≤ 2 := by
  have hy : Blocks.dinf y x ≤ 1 := by
    rcases h with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
    · rw [dinf_self'' T]; omega
    · rw [Blocks.dinf_comm]; exact dinf_add_unit y ν
    · rw [Blocks.dinf_comm]; exact dinf_add_unit y μ
    · rw [dinf_self'' T]; omega
  exact ⟨hy, (dinf_add_unit_le T y x μ).trans (by omega),
    (dinf_add_unit_le T y x ν).trans (by omega)⟩

open scoped Classical in
set_option maxHeartbeats 2100000 in
-- The boxes through a bond have scale within one of the initial site.
/-- At the sites read by the elliptic operator both the scale and the
weighted distance are controlled by the observation site. -/
theorem elliptic_stencil_scale_distance (T : SeqDom)
    (hRM : 18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (x z : Site (SequenceAverages.N0 T)) (μ : Fin 4)
    (hz : Blocks.dinf z x ≤ 2 ∨
      ∃ q ∈ QB T, (x, μ) ∈ Bq T q.1 q.2.1 q.2.2 ∧ z ∈ Xc T q.1 q.2.1 q.2.2) :
    T.toDomSeq.sc z ≤ T.toDomSeq.sc x + 1 ∧ T.dF x z ≤ 16 * T.L := by
  have hL : (3 : ℝ) ≤ T.L := by exact_mod_cast T.three_le_L
  have hL₁ : (1 : ℝ) ≤ T.L := by linarith
  have hRM₁ : 1 ≤ T.R * T.L ^ T.mM := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.ne_of_gt (zero_lt_one.trans_le T.one_le_R)) (pow_ne_zero _ T.Lpos.ne'))
  have ha : (1 : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc x := one_le_pow₀ hL₁
  rcases hz with hnear | ⟨q, hq, hxq, hzq⟩
  · have hd : (Blocks.dinf x z : ℝ) ≤ 2 := by rw [Blocks.dinf_comm]; exact_mod_cast hnear
    have hh := mul_le_mul_of_nonneg_right hRM (by positivity : 0 ≤ (T.L : ℝ) ^ T.toDomSeq.sc x)
    refine ⟨sc_le_succ_of_near T hRM₁ (by
      have he := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 18 * (T.L : ℝ))
      linarith), ?_⟩
    have hdF := T.dF_le_near (c := 3) (by linarith) x z (by linarith)
    have hd₁ : (Blocks.d1 x z : ℝ) ≤ 4 * Blocks.dinf x z := by exact_mod_cast d1_le_four_dinf T x z
    exact hdF.trans ((div_le_self (by positivity) (one_le_pow₀ hL₁)).trans (by linarith))
  · have hx : x ∈ Xc T q.1 q.2.1 q.2.2 := (Finset.mem_filter.mp hxq).2.1
    have hp : q.1 ≤ T.toDomSeq.sc x + 1 :=
      Xc_scale T (by linarith : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) hq hx
    have hd : (Blocks.dinf x z : ℝ) ≤ 2 * (T.L : ℝ) ^ q.1 := by exact_mod_cast dinf_Xc_pair T hx hzq
    have hpow := pow_le_pow_right₀ hL₁ hp
    refine ⟨sc_le_succ_of_near T hRM₁ ?_, Xc_dF T hRM hRM₁ hq hx hzq⟩
    refine hd.trans ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans ?_)
    rw [pow_succ]
    have he := mul_le_mul_of_nonneg_right (show 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) by linarith)
      (by positivity : 0 ≤ (T.L : ℝ) ^ T.toDomSeq.sc x)
    linarith

open scoped Classical in
set_option maxHeartbeats 5000000 in
-- The scale factors of the constraint contribution cancel using the 24-box bound.
/-- The local elliptic commutator with explicit scaled value, gradient
and curvature bounds on its stencil. -/
theorem elliptic_cutoff_commutator_scaled (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (h : Site (SequenceAverages.N0 T) → ℝ)
    (v : Form1 N (SequenceAverages.N0 T)) (μ : Fin 4) (x : Site (SequenceAverages.N0 T))
    (hn : 1 < SequenceAverages.N0 T)
    (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    {m m₂ V₀ G₀ ω K : ℝ} (hm : 0 ≤ m) (hm₂ : 0 ≤ m₂)
    (hV₀ : 0 ≤ V₀) (hG₀ : 0 ≤ G₀) (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K)
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let a := SequenceAverages.a0 T
    let L := (T.L : ℝ)
    let u := L ^ T.toDomSeq.sc x
    (∀ z t, |h z - h t| ≤ a * m * (Blocks.dinf z t : ℝ)) →
    (∀ b₁ κ₁ b₂ κ₂, |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) -
        h (x + sh b₂ κ₂) + h x| ≤ a ^ 2 * m₂) →
    (∀ k ν z, Blocks.dinf z x ≤ 2 → ‖Dfw (a : ℂ) U ν (v k) z‖ ≤ a * (L * u) * G₀) →
    (∀ k z, (Blocks.dinf z x ≤ 2 ∨
        ∃ q ∈ QB T, (x, μ) ∈ Bq T q.1 q.2.1 q.2.2 ∧ z ∈ Xc T q.1 q.2.1 q.2.2) →
        ‖v k z‖ ≤ a ^ 2 * (L * u) ^ 2 * V₀) →
    (∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x → ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤ ω * u⁻¹) →
    (∀ (B : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        q ∈ QB T → ‖Qat T U B q‖ ≤ K * ((L ^ q.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖B b.2 b.1‖) →
    ‖(HL h (Asop T hG U v) - Asop T hG U (HL h v)) μ x‖ ≤
      160 * (m * a * u) * L * G₀ +
        (10 * (m₂ * a ^ 2 * u ^ 2) * L ^ 2 +
          504 * ((N : ℝ) * Real.sqrt N) * ω * (m * a * u) * L ^ 2 +
          768 * N * K ^ 2 * (m * a * u) * L ^ 3) * V₀ := by
  dsimp only
  intro hLip h₂ hGrad hVal hP hQ
  let a := SequenceAverages.a0 T
  let L := (T.L : ℝ)
  let u := L ^ T.toDomSeq.sc x
  let V := a ^ 2 * (L * u) ^ 2 * V₀
  let D := a * (L * u) * G₀
  let η (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4) := 2 * m * a * L ^ q.1
  let X := (QB T).filter fun q => (x, μ) ∈ Bq T q.1 q.2.1 q.2.2
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hL₀ : 0 < L := by dsimp only [L]; exact_mod_cast T.Lpos
  have hL₁ : 1 ≤ L := by dsimp only [L]; exact_mod_cast T.Lpos
  have hu : 0 < u := pow_pos hL₀ _
  have hu₁ : 1 ≤ u := one_le_pow₀ hL₁
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hω' : ω * u⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv]
    exact (div_le_self hω₀ hu₁).trans hω
  have h1 (b : Bool) (κ : Fin 4) (z : Site (SequenceAverages.N0 T)) :
      |h (z + sh b κ) - h z| ≤ a * m := by
    have hd : (Blocks.dinf (z + sh b κ) z : ℝ) ≤ 1 := by
      exact_mod_cast dinf_shv_le T b κ z
    exact (hLip _ _).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (mul_one _))
  have hclose (y : Site (SequenceAverages.N0 T)) (hy : Blocks.dinf y x ≤ 2) :
      ‖(h x : ℂ) - (h y : ℂ)‖ ≤ 2 * ‖(a : ℂ)‖ * m := by
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have hd : (Blocks.dinf x y : ℝ) ≤ 2 := by rw [Blocks.dinf_comm]; exact_mod_cast hy
    exact (hLip x y).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))
  have hη (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4) (_ : q ∈ QB T)
      (_ : (x, μ) ∈ Bq T q.1 q.2.1 q.2.2) (b : Site (SequenceAverages.N0 T) × Fin 4)
      (hb : b ∈ Bq T q.1 q.2.1 q.2.2) : |h b.1 - h q.2.1| ≤ η q := by
    have hd : (Blocks.dinf b.1 q.2.1 : ℝ) ≤ 2 * L ^ q.1 := by
      dsimp only [L]
      exact_mod_cast (dinf_Xc T (Finset.mem_filter.mp hb).2.1).1
    refine (hLip _ _).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
    dsimp only [η]
    ring
  have hAp (μ' ν' : Fin 4) (y : Site (SequenceAverages.N0 T)) (_ : μ' < ν')
      (hy : Contains μ' ν' y μ x) :
      ‖v μ' y‖ ≤ V ∧ ‖v ν' (y + unit _ μ')‖ ≤ V ∧
        ‖v μ' (y + unit _ ν')‖ ≤ V ∧ ‖v ν' y‖ ≤ V := by
    obtain ⟨h0, hμ, hν⟩ := elliptic_plaquette_near T hy
    exact ⟨hVal _ _ (Or.inl (by omega)), hVal _ _ (Or.inl hμ), hVal _ _ (Or.inl hν),
      hVal _ _ (Or.inl (by omega))⟩
  have hhp (μ' ν' : Fin 4) (y : Site (SequenceAverages.N0 T)) (_ : μ' < ν')
      (hy : Contains μ' ν' y μ x) :
      ‖(h x : ℂ) - (h y : ℂ)‖ ≤ 2 * ‖(a : ℂ)‖ * m ∧
        ‖(h x : ℂ) - (h (y + unit _ μ') : ℂ)‖ ≤ 2 * ‖(a : ℂ)‖ * m ∧
        ‖(h x : ℂ) - (h (y + unit _ ν') : ℂ)‖ ≤ 2 * ‖(a : ℂ)‖ * m := by
    obtain ⟨h0, hμ, hν⟩ := elliptic_plaquette_near T hy
    exact ⟨hclose y (by omega), hclose _ hμ, hclose _ hν⟩
  have hraw := Kterm_site T hG hn U h v μ x 1
    (a := a) (m := m) (m₂ := m₂) (G' := D) (Mx := V) (M' := V) (Mq := V) (K := K)
    ha hm hω' hK hV η hlink h1 h₂ hGrad
    (fun k => hVal k x (Or.inl (by rw [dinf_self'' T]; omega))) hP hhp hAp hQ hη
    (fun q hq hx b hb => hVal b.2 b.1 (Or.inr ⟨q, hq, hx, (Finset.mem_filter.mp hb).2.1⟩))
  have hcard := card_QB_bond T hRM (x, μ)
  have hsumBound :
      (a ^ 2)⁻¹ * ∑ q ∈ X, (L ^ q.1) ^ 2 * ((L ^ q.1) ^ 4)⁻¹ * (16 * K ^ 2 * η q * V) ≤
        768 * K ^ 2 * (m * a * u) * L ^ 3 * V₀ := by
    rw [Finset.mul_sum]
    let c := 32 * K ^ 2 * (m * a * u) * L ^ 3 * V₀
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    calc
      _ ≤ ∑ _q ∈ X, c := by
        refine Finset.sum_le_sum fun q hq' => ?_
        obtain ⟨hq, hx⟩ := Finset.mem_filter.mp hq'
        have hs := hcard.2 q hq hx
        have hp : u ≤ L ^ q.1 * L := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ hL₁ hs
        have hqp : 0 < L ^ q.1 := pow_pos hL₀ _
        have hinv : (L ^ q.1)⁻¹ ≤ L * u⁻¹ := by
          rw [← one_div (L ^ q.1), ← div_eq_mul_inv]
          exact (div_le_div_iff₀ hqp hu).mpr (by simpa only [one_mul, mul_comm L] using hp)
        calc
          _ = (32 * K ^ 2 * m * a * (L * u) ^ 2 * V₀) * (L ^ q.1)⁻¹ := by
            dsimp only [η, V]
            field_simp [ha.ne', hqp.ne'] <;> ring
          _ ≤ (32 * K ^ 2 * m * a * (L * u) ^ 2 * V₀) * (L * u⁻¹) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = c := by dsimp only [c]; field_simp [hu.ne'] <;> ring
      _ = (X.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 24 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.1) hc
      _ = _ := by dsimp only [c]; ring
  change ‖(HL h (Asop T hG U v) - Asop T hG U (HL h v)) μ x‖ ≤ _
  refine hraw.trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le, norm_one, mul_one]
  rw [mul_assoc (N : ℝ) ((a ^ 2)⁻¹)]
  change 10 * (8 * m * (2 * D) + m₂ * V) +
    252 * ((N : ℝ) * Real.sqrt N) * (a ^ 2)⁻¹ * (ω * u⁻¹) * (2 * a * m * V) +
    (N : ℝ) * ((a ^ 2)⁻¹ * ∑ q ∈ X, (L ^ q.1) ^ 2 * ((L ^ q.1) ^ 4)⁻¹ * (16 * K ^ 2 * η q * V)) ≤ _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumBound (Nat.cast_nonneg N))).trans_eq ?_
  dsimp only [D, V]
  field_simp [ha.ne', hu.ne'] <;> ring

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

open scoped Classical in
set_option maxHeartbeats 5300000 in
-- The cutoff slope at the scale of the observation site is bounded by L over M.
/-- The elliptic commutator in the retained vector remainder, from the
local vector Green profiles and the regional curvature and averaging bounds. -/
theorem vector_dirichlet_elliptic_bound_of_site_profiles_local
    (U : Config N (SequenceAverages.N0 S))
    (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hFine : 1 < SequenceAverages.N0 S) (J : Forms) (μ : Fin 4) (x y₀ : Fine) (hx : S.ef x ∈ ΩD)
    {V₀ G₀ ω K ρ C1 C2 : ℝ} (hV₀ : 0 ≤ V₀) (hG₀ : 0 ≤ G₀)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let a := SequenceAverages.a0 T
    let H : Op := HL (hWDir S hM hR hD q)
    let v := vectorCubeGreen hM hR hme heM hD hG U q (H J)
    let k₁ := 776 * max C1 3 * S.L + 3
    let k₂ := (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 2
    let B := 160 * k₁ * (S.L : ℝ) ^ 2 * G₀ +
      (10 * k₂ * (S.L : ℝ) ^ 4 + 504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * (S.L : ℝ) ^ 3 +
        768 * N * K ^ 2 * k₁ * (S.L : ℝ) ^ 4) * V₀
    (∀ k ν : Fin 4, ∀ t : Site (SequenceAverages.N0 T), ‖Dfw (a : ℂ) U ν (v k) t‖ ≤
      a * (T.L : ℝ) ^ T.toDomSeq.sc t * G₀ * Real.exp (-(ρ * T.dF t y₀))) →
    (∀ k, ∀ t : Site (SequenceAverages.N0 T), ‖v k t‖ ≤
      a ^ 2 * ((T.L : ℝ) ^ T.toDomSeq.sc t) ^ 2 * V₀ * Real.exp (-(ρ * T.dF t y₀))) →
    (∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    ‖(H (Asop S hG U v) - Asop S hG U (H v)) μ x‖ ≤
      B / (S.L : ℝ) ^ S.mM * Real.exp (16 * (S.L : ℝ) * ρ) *
        Real.exp (-(ρ * T.dF x y₀)) := by
  classical
  dsimp only
  intro hGrad hVal hP hQ
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let v := vectorCubeGreen hM hR hme heM hD hG U q (H J)
  let a := SequenceAverages.a0 T
  let L := (S.L : ℝ)
  let M := L ^ S.mM
  let s := sM S q.1
  let r := L ^ (q.1 : ℕ)
  let u := L ^ T.toDomSeq.sc x
  let k₁ := 776 * max C1 3 * S.L + 3
  let k₂ := (1000 * C2 + 6000000 * max C1 3 ^ 2) * L ^ 2
  let B := 160 * k₁ * L ^ 2 * G₀ +
    (10 * k₂ * L ^ 4 + 504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * L ^ 3 +
      768 * N * K ^ 2 * k₁ * L ^ 4) * V₀
  have hL₀ : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₁ : 1 ≤ L := by dsimp only [L]; exact_mod_cast (show 1 ≤ S.L from S.Lpos)
  have hm : 0 < M := pow_pos hL₀ _
  have hm₁ : 1 ≤ M := one_le_pow₀ hL₁
  have hr : 0 < r := pow_pos hL₀ _
  have ha : 0 < a := SequenceAverages.a0_pos T
  have hs : 0 < s := sM_pos (S := S) q.1
  have h₃ : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have hk₂ : 0 ≤ k₂ := by dsimp only [k₂]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL : (T.L : ℝ) = L := rfl
  have hRMT₂ : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have ht : 18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := hRMT
    linarith only [ht, hL, hL₁]
  by_cases hxNear : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ s
  · have hmA : s = M * r * a := by
      change sM S q.1 = _ * _ * eta S.L S.k
      dsimp only [sM, sp, M, r, L]
      push_cast
      ring
    have hsc : T.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
      rw [sc_near_eq hM hR hqt hme heM (hxNear.trans (by linarith))]
      exact sc_le_of_near hM hR hqt (hxNear.trans (by linarith))
    have hu : u ≤ L * r := by
      rw [show L * r = L ^ ((q.1 : ℕ) + 1) by dsimp only [r]; rw [pow_succ']]
      exact pow_le_pow_right₀ hL₁ hsc
    have hp : a * u / s ≤ L / M := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu ha.le) hs.le).trans_eq ?_
      rw [hmA]
      field_simp [hm.ne', ha.ne', hr.ne'] <;> ring
    let m := k₁ / s
    let m₂ := k₂ / s ^ 2
    have hm0 : 0 ≤ m := div_nonneg hk₁ hs.le
    have hm20 : 0 ≤ m₂ := div_nonneg hk₂ (by positivity)
    have hmau : m * a * u ≤ k₁ * L / M := by
      calc
        _ = k₁ * (a * u / s) := by dsimp only [m]; ring
        _ ≤ k₁ * (L / M) := mul_le_mul_of_nonneg_left hp hk₁
        _ = _ := by ring
    have hm2au : m₂ * a ^ 2 * u ^ 2 ≤ k₂ * L ^ 2 / M := by
      have hf := pow_le_pow_left₀ (by dsimp only [u]; positivity : 0 ≤ a * u / s) hp 2
      calc
        _ = k₂ * (a * u / s) ^ 2 := by dsimp only [m₂]; ring
        _ ≤ k₂ * (L / M) ^ 2 := mul_le_mul_of_nonneg_left hf hk₂
        _ = (k₂ * L ^ 2 / M) / M := by ring
        _ ≤ _ := div_le_self (by positivity) hm₁
    have hLip (z t : Site (SequenceAverages.N0 T)) : |h z - h t| ≤ a * m * (Blocks.dinf z t : ℝ) := by
      have hv := hWDir_lip S hM hR hD hC10 hC1 q z t
      refine hv.trans_eq ?_
      change k₁ / s * ((Blocks.dinf z t : ℝ) * a) = _
      dsimp only [m]
      ring
    have h2 (b i) (b' i') :
        |h (x + sh b i + sh b' i') - h (x + sh b i) - h (x + sh b' i') + h x| ≤ a ^ 2 * m₂ := by
      refine (dir_cutoff_signed_second hM hR hD hC10 hC1 hC20 hC2 q x hx b i b' i').trans_eq ?_
      change k₂ * a ^ 2 / s ^ 2 = _
      dsimp only [m₂]
      ring
    let E := Real.exp (16 * L * ρ) * Real.exp (-(ρ * T.dF x y₀))
    have hcExp (t : Site (SequenceAverages.N0 T)) (ht : T.dF x t ≤ 16 * L) :
        Real.exp (-(ρ * T.dF t y₀)) ≤ E := by
      dsimp only [E]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri := (T.dF_triangle x t y₀).trans (add_le_add ht le_rfl)
      have := mul_le_mul_of_nonneg_left htri hρ
      linarith
    have hpa (t : Site (SequenceAverages.N0 T)) (ht : T.toDomSeq.sc t ≤ T.toDomSeq.sc x + 1) :
        (T.L : ℝ) ^ T.toDomSeq.sc t ≤ L * u := by
      rw [hL, show L * u = L ^ (T.toDomSeq.sc x + 1) by dsimp only [u]; rw [pow_succ']]
      exact pow_le_pow_right₀ hL₁ ht
    have hg (k ν : Fin 4) (t : Site (SequenceAverages.N0 T)) (ht : Blocks.dinf t x ≤ 2) :
        ‖Dfw (a : ℂ) U ν (v k) t‖ ≤ a * ((T.L : ℝ) * u) * (G₀ * E) := by
      obtain ⟨hts, htd⟩ := elliptic_stencil_scale_distance T hRMT x t μ (Or.inl ht)
      have hpow := hpa t hts
      have he := hcExp t (by simpa only [hL] using htd)
      refine (hGrad k ν t).trans ?_
      rw [hL]
      calc
        _ ≤ a * (L * u) * G₀ * E := by gcongr
        _ = _ := by ring
    have hval (k : Fin 4) (t : Site (SequenceAverages.N0 T))
        (ht : Blocks.dinf t x ≤ 2 ∨
          ∃ q' ∈ QB T, (x, μ) ∈ Bq T q'.1 q'.2.1 q'.2.2 ∧ t ∈ Xc T q'.1 q'.2.1 q'.2.2) :
        ‖v k t‖ ≤ a ^ 2 * ((T.L : ℝ) * u) ^ 2 * (V₀ * E) := by
      obtain ⟨hts, htd⟩ := elliptic_stencil_scale_distance T hRMT x t μ ht
      have hpow := hpa t hts
      have he := hcExp t (by simpa only [hL] using htd)
      refine (hVal k t).trans ?_
      rw [hL]
      calc
        _ ≤ a ^ 2 * (L * u) ^ 2 * V₀ * E := by gcongr
        _ = _ := by ring
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hraw := elliptic_cutoff_commutator_scaled hG T U h v μ x hFine
      (by exact_mod_cast hRMT₂) hm0 hm20 (mul_nonneg hV₀ hE) (mul_nonneg hG₀ hE)
      hω₀ hω hK hlink hLip h2 hg hval hP hQ
    have hK := K_near_eq_for_cutoff hM hR hqt hme heM hG hM2 hRMS hRMT₂ hn U h v μ hxNear
    change ‖(H (Asop S hG U v) - Asop S hG U (H v)) μ x‖ ≤ _
    rw [hK]
    refine hraw.trans ?_
    change 160 * (m * a * u) * L * (G₀ * E) +
        (10 * (m₂ * a ^ 2 * u ^ 2) * L ^ 2 + 504 * ((N : ℝ) * Real.sqrt N) * ω * (m * a * u) * L ^ 2 +
          768 * N * K ^ 2 * (m * a * u) * L ^ 3) * (V₀ * E) ≤ _
    calc
      _ ≤ 160 * (k₁ * L / M) * L * (G₀ * E) +
          (10 * (k₂ * L ^ 2 / M) * L ^ 2 +
            504 * ((N : ℝ) * Real.sqrt N) * ω * (k₁ * L / M) * L ^ 2 +
            768 * N * K ^ 2 * (k₁ * L / M) * L ^ 3) * (V₀ * E) := by gcongr
      _ = B / M * E := by dsimp only [B]; ring
      _ = _ := by dsimp only [E, L]; ring
  · have hzero := K_far_of_support hM hR hqt hG hML hRMS hn U h
      (fun _ hz => dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hz)) v μ (lt_of_not_ge hxNear)
    change ‖(H (Asop S hG U v) - Asop S hG U (H v)) μ x‖ ≤ _
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hB hm.le) (Real.exp_pos _).le) (Real.exp_pos _).le


open scoped Classical in
set_option maxHeartbeats 5300000 in
-- The cutoff slope at the scale of the observation site is bounded by L over M.
/-- The elliptic commutator in the retained vector remainder, from the
local vector Green profiles and the regional curvature and averaging bounds. -/
theorem vector_dirichlet_elliptic_bound_of_site_profiles
    (U : Config N (SequenceAverages.N0 S))
    (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hFine : 1 < SequenceAverages.N0 S) (J : Forms) (μ : Fin 4) (x y₀ : Fine) (hx : S.ef x ∈ ΩD)
    {V₀ G₀ ω K ρ C1 C2 : ℝ} (hV₀ : 0 ≤ V₀) (hG₀ : 0 ≤ G₀)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let a := SequenceAverages.a0 T
    let H : Op := HL (hWDir S hM hR hD q)
    let v := vectorCubeGreen hM hR hme heM hD hG U q (H J)
    let k₁ := 776 * max C1 3 * S.L + 3
    let k₂ := (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 2
    let B := 160 * k₁ * (S.L : ℝ) ^ 2 * G₀ +
      (10 * k₂ * (S.L : ℝ) ^ 4 + 504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * (S.L : ℝ) ^ 3 +
        768 * N * K ^ 2 * k₁ * (S.L : ℝ) ^ 4) * V₀
    (∀ k ν : Fin 4, ∀ t : Site (SequenceAverages.N0 T), ‖Dfw (a : ℂ) U ν (v k) t‖ ≤
      a * (T.L : ℝ) ^ T.toDomSeq.sc t * G₀ * Real.exp (-(ρ * T.dF t y₀))) →
    (∀ k, ∀ t : Site (SequenceAverages.N0 T), ‖v k t‖ ≤
      a ^ 2 * ((T.L : ℝ) ^ T.toDomSeq.sc t) ^ 2 * V₀ * Real.exp (-(ρ * T.dF t y₀))) →
    (∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    ‖(H (Asop S hG U v) - Asop S hG U (H v)) μ x‖ ≤
      B / (S.L : ℝ) ^ S.mM * Real.exp ((16 * S.L + 2) * ρ) *
        Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y₀)) := by
  dsimp only
  intro hGrad hVal hP hQ
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  have hr := vector_dirichlet_elliptic_bound_of_site_profiles_local hG hM hR hme heM hD
    U hM2 hML hRMS hn q hq hRMT hFine J μ x y₀ hx hV₀ hG₀ hω₀ hω hK hρ hC10 hC1 hC20 hC2
    hlink hGrad hVal hP hQ
  refine hr.trans ?_
  have hdist : S.dF (bc S.toDomSeq x) y₀ ≤ T.dF x y₀ + 2 := by
    have hbc := dF_bc_le S x
    rw [S.dF_comm x (bc S.toDomSeq x)] at hbc
    have hf : S.dF x y₀ ≤ T.dF x y₀ := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) x y₀
    exact (S.dF_triangle (bc S.toDomSeq x) x y₀).trans ((add_le_add hbc hf).trans_eq (add_comm _ _))
  have hE : Real.exp (16 * (S.L : ℝ) * ρ) * Real.exp (-(ρ * T.dF x y₀)) ≤
      Real.exp ((16 * S.L + 2) * ρ) * Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y₀)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hdist hρ])
  let L := (S.L : ℝ)
  let k₁ := 776 * max C1 3 * L + 3
  let k₂ := (1000 * C2 + 6000000 * max C1 3 ^ 2) * L ^ 2
  let B := 160 * k₁ * L ^ 2 * G₀ +
    (10 * k₂ * L ^ 4 + 504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * L ^ 3 +
      768 * N * K ^ 2 * k₁ * L ^ 4) * V₀
  have hB : 0 ≤ B / L ^ S.mM := by dsimp only [B, k₁, k₂, L]; positivity
  change B / L ^ S.mM * Real.exp (16 * L * ρ) * Real.exp (-(ρ * T.dF x y₀)) ≤
    B / L ^ S.mM * Real.exp ((16 * L + 2) * ρ) * Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y₀))
  simp only [mul_assoc (B / L ^ S.mM)]
  exact mul_le_mul_of_nonneg_left hE hB


open scoped Classical in
set_option maxHeartbeats 3300000 in
-- The cutoff and the original source block agree with a single clipped source block.
/-- The forward elliptic contribution on a retained bond, for a
single-block input to the actual clipped vector Green operator. -/
theorem vector_dirichlet_elliptic_bound
    (U : Config N (SequenceAverages.N0 S))
    (hM2 : 2 ≤ S.mM) (hM3 : 3 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hFine : 1 < SequenceAverages.N0 S) (J : Forms) (μ : Fin 4) (x : Fine) (y₀ : Bp S) (hx : S.ef x ∈ ΩD)
    {Bv Bg ω K ρ C1 C2 m : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hm : 0 ≤ m)
    (hJ : ∀ μ x, ‖J μ x‖ ≤ m)
    (hsupp : ∀ μ x, bc S.toDomSeq x ≠ y₀.1 → J μ x = 0)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N)
    (hKernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let H : Op := HL (hWDir S hM hR hD q)
    let v := vectorCubeGreen hM hR hme heM hD hG U q (H J)
    let k₁ := 776 * max C1 3 * S.L + 3
    let k₂ := (1000 * C2 + 6000000 * max C1 3 ^ 2) * (S.L : ℝ) ^ 2
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let G' := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
    let B := 160 * k₁ * (S.L : ℝ) ^ 2 * G' +
      (10 * k₂ * (S.L : ℝ) ^ 4 + 504 * ((N : ℝ) * Real.sqrt N) * ω * k₁ * (S.L : ℝ) ^ 3 +
        768 * N * K ^ 2 * k₁ * (S.L : ℝ) ^ 4) * V
    (∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤ ω * ((T.L : ℝ) ^ T.toDomSeq.sc x)⁻¹) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
        q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    ‖(H (Asop S hG U v) - Asop S hG U (H v)) μ x‖ ≤
      B / (S.L : ℝ) ^ S.mM * Real.exp ((16 * S.L + 2) * ρ) *
        Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y₀.1)) * m := by
  classical
  dsimp only
  intro hP hQ
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let v := F (H J)
  have hsource (k : Fin 4) (z : Fine) (hz : (H J) k z ≠ 0) :
      h z ≠ 0 ∧ bc S.toDomSeq z = y₀.1 := by
    refine ⟨fun hh => hz ?_, ?_⟩
    · change (h z : ℂ) • J k z = 0
      simp [hh]
    · by_contra hh
      apply hz
      change (h z : ℂ) • J k z = 0
      rw [hsupp k z hh, smul_zero]
  change ‖(H (Asop S hG U v) - Asop S hG U (H v)) μ x‖ ≤ _
  by_cases hy : y₀ ∈ ptsB hM hR q
  · have hNear (z : Fine) (hz : bc S.toDomSeq z = y₀.1) :
        dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
      have hh := near_of_ptsQ hM hR hqt hM3 ((mem_ptsB hM hR).mp hy) hz
      linarith [sM_pos (S := S) q.1]
    have hdet : y₀.1 ∈ detB T.toDomSeq :=
      (detB_near_iff hM hR hqt hme heM (hNear _ (bc_of_detB S y₀.2))).mpr y₀.2
    let p : Bp T := ⟨y₀.1, hdet⟩
    let UT : Config N (SequenceAverages.N0 T) := U
    let FT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := F
    let JT : Form1 N (SequenceAverages.N0 T) := H J
    have hJT (k : Fin 4) (z : Site (SequenceAverages.N0 T)) : ‖JT k z‖ ≤ m := by
      have hmem : h z ∈ Set.Icc (0 : ℝ) 1 := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
      change ‖(h z : ℂ) • J k z‖ ≤ m
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hmem.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hmem.2).trans (hJ k z)
    have hsrc (k : Fin 4) (z : Site (SequenceAverages.N0 T)) (hz : bc T.toDomSeq z ≠ p.1) : JT k z = 0 := by
      by_contra hh
      have hs := (hsource k z hh).2
      exact hz ((bc_local_eq hM hR hqt hme heM (hNear z hs)).trans hs)
    have hKernel' : ClippedVectorKernel T UT FT Bv Bg := hKernel
    obtain ⟨hValue, hGradient⟩ := clipped_vector_site_profiles T UT FT hBv hBg hρ hρv hKernel' p JT hm hJT hsrc
    have hb := vector_dirichlet_elliptic_bound_of_site_profiles hG hM hR hme heM hD U
      hM2 hML hRMS hn q hq hRMT hFine J μ x y₀.1 hx
      (by positivity : 0 ≤ 2 * Real.sqrt N * Bv * m * Real.exp (2 * ρ))
      (by positivity : 0 ≤ 2 * Real.sqrt N * Bg * m * Real.exp (2 * ρ))
      hω₀ hω hK hρ hC10 hC1 hC20 hC2 hlink hGradient hValue hP hQ
    exact hb.trans_eq (by ring)
  · have hzero : H J = 0 := by
      funext k z
      by_contra hh
      obtain ⟨hh', hbc⟩ := hsource k z hh
      have hmem := dir_cutoff_block_mem hM hR hD hh'
      exact hy ((Subtype.ext hbc : (⟨bc S.toDomSeq z, bc_mem_detB S z⟩ : Bp S) = y₀) ▸ hmem)
    have hv0 : v = 0 := by dsimp only [v]; rw [hzero, map_zero]
    rw [hv0]
    simp only [map_zero, sub_self, Pi.zero_apply, norm_zero]
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    positivity

end WalkLocal
end CoreLean
