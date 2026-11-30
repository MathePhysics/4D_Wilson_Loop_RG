/-
`lem:walk-small` of BALABAN_CORE.tex on the fine lattice of a sequence (`a₀ = 1`), for a torus larger than the cubes of the
walks (`20Ma_k < ℓ_𝕋`, the remark before `thm:walks`): for a gauge field `U₀` regular on the wide class with the constant `α₀` (`RegWide` of the
fine model, block size `M = L^{m_M}`) and a configuration `𝐔 = e^{iA''}U₀` whose complex part satisfies the bounds of
`eq:regular-complex` with `α₁`, `𝐔` is small on every cube `□̃⁹` of the walks with the numbers `(20L³Mα₀, L²α₁)`.

The cube `□̃⁹` lifts to a box of side `20Ma_j` of the covering space (`mem_tcube_iff`, `lift_bond`), which contains the
site of `site_of_walkCube` and is a cube of the wide class of the index `j` or `j - 1` (`wide_class_lift20`); `RegWide`
gives the gauge transformation and the `1`-form on it, transported to the sites by the lift.

* `walk_small`.
-/
import CoreLean.WalkLift

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The value bound of the wide class in the unit of the scale `j`, for `i ≥ j - 1`. -/
lemma wide_bnd1 {L α₀ a : ℝ} (hL : 1 ≤ L) (hα : 0 ≤ α₀) {m i j : ℕ} (hji : j ≤ i + 1)
    (ha : a ≤ ((20 * L ^ m * L ^ j) / L ^ i) * α₀ / L ^ i) : L ^ j * a ≤ 20 * L ^ (m + 3) * α₀ := by
  have hL0 : 0 < L := by linarith
  have hPi : 0 < L ^ i := by positivity
  have hX : L ^ j / L ^ i ≤ L := by
    rw [div_le_iff₀ hPi]
    calc L ^ j ≤ L ^ (i + 1) := pow_le_pow_right₀ hL hji
      _ = L * L ^ i := by ring
  have hX0 : 0 ≤ L ^ j / L ^ i := by positivity
  have e : L ^ j * (((20 * L ^ m * L ^ j) / L ^ i) * α₀ / L ^ i) = 20 * L ^ m * α₀ * (L ^ j / L ^ i) ^ 2 := by
    field_simp
  have hX2 : (L ^ j / L ^ i) ^ 2 ≤ L ^ 3 := by
    have := pow_le_pow_left₀ hX0 hX 2
    nlinarith [pow_le_pow_right₀ hL (show 2 ≤ 3 by norm_num)]
  calc L ^ j * a ≤ L ^ j * (((20 * L ^ m * L ^ j) / L ^ i) * α₀ / L ^ i) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 20 * L ^ m * α₀ * (L ^ j / L ^ i) ^ 2 := e
    _ ≤ 20 * L ^ m * α₀ * L ^ 3 := mul_le_mul_of_nonneg_left hX2 (by positivity)
    _ = 20 * L ^ (m + 3) * α₀ := by ring

/-- The difference bound of the wide class in the unit of the scale `j`, for `i ≥ j - 1`. -/
lemma wide_bnd2 {L α₀ a : ℝ} (hL : 1 ≤ L) (hα : 0 ≤ α₀) {m i j : ℕ} (hji : j ≤ i + 1)
    (ha : a ≤ ((20 * L ^ m * L ^ j) / L ^ i) * α₀ / L ^ (2 * i)) : (L ^ j) ^ 2 * a ≤ 20 * L ^ (m + 3) * α₀ := by
  have hL0 : 0 < L := by linarith
  have hPi : 0 < L ^ i := by positivity
  have hX : L ^ j / L ^ i ≤ L := by
    rw [div_le_iff₀ hPi]
    calc L ^ j ≤ L ^ (i + 1) := pow_le_pow_right₀ hL hji
      _ = L * L ^ i := by ring
  have hX0 : 0 ≤ L ^ j / L ^ i := by positivity
  have e : (L ^ j) ^ 2 * (((20 * L ^ m * L ^ j) / L ^ i) * α₀ / L ^ (2 * i)) =
      20 * L ^ m * α₀ * (L ^ j / L ^ i) ^ 3 := by
    rw [pow_mul]; field_simp; ring
  have hX3 : (L ^ j / L ^ i) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hX0 hX 3
  calc (L ^ j) ^ 2 * a ≤ (L ^ j) ^ 2 * (((20 * L ^ m * L ^ j) / L ^ i) * α₀ / L ^ (2 * i)) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 20 * L ^ m * α₀ * (L ^ j / L ^ i) ^ 3 := e
    _ ≤ 20 * L ^ m * α₀ * L ^ 3 := mul_le_mul_of_nonneg_left hX3 (by positivity)
    _ = 20 * L ^ (m + 3) * α₀ := by ring

set_option maxHeartbeats 6400000 in
/-- **`lem:walk-small`**: a configuration `e^{iA''}U₀`, `U₀` regular on the wide class, is small on every `□̃⁹`. -/
theorem walk_small [NeZero N] {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {G : GaugeGroup N} {U0 : Config N (SequenceAverages.N0 S)} {α₀ : ℝ} (hα0 : 0 ≤ α₀)
    (hreg : (S.toDomSeq).RegWide G S.mM U0 α₀ Set.univ)
    {A'' : Fin 4 → Site (SequenceAverages.N0 S) → Mat} (hA''c : ∀ μ x, A'' μ x ∈ G.lieC) {α₁ : ℝ} (hα₁ : 0 ≤ α₁)
    (hA''v : ∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁)
    (hA''d : ∀ i μ ν x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → S.ef (x + unit _ ν) ∈ S.Ω i →
      S.ef (x + unit _ μ + unit _ ν) ∈ S.Ω i →
      ((S.L : ℝ) ^ i) ^ 2 * ‖Ad (U0 μ x) (A'' ν (x + unit _ μ)) - A'' ν x‖ ≤ α₁)
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x = expU (Complex.I • A'' μ x) * U0 μ x)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q) :
    SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 9) U (20 * (S.L : ℝ) ^ (S.mM + 3) * α₀)
      ((S.L : ℝ) ^ 2 * α₁) := by
  classical
  set j : ℕ := (q.1 : ℕ) with hjdef
  have hjk : j ≤ S.k := Nat.lt_succ_iff.1 q.1.2
  set Q := tcube S q.1 (cubeC hM hR (q := q)) 9
  set cI := cubeCI hM hR q
  set c0 := cubeC0 hM hR q
  have hWc := isWalkCube_of_InD hM hR hq
  have hsMp := sM_pos (S := S) q.1
  obtain ⟨x0, hx0d, hx0j, hx0j1⟩ := site_of_walkCube hWc
  have hx0Q : x0 ∈ Q := by
    show dist (S.ef x0) (cubeC hM hR (q := q)) ≤ ((9 : ℕ) + 1 : ℝ) * sM S q.1
    have : dist (S.ef x0) (cubeC hM hR (q := q)) ≤ sM S q.1 := hx0d
    push_cast; linarith
  have hboxsz : 2 * (9 + 1) * S.L ^ (S.mM + j) = 20 * (S.toDomSeq).L ^ S.mM * (S.toDomSeq).L ^ j := by
    show _ = 20 * S.L ^ S.mM * S.L ^ j
    rw [pow_add]; ring
  have hboxQ : ∀ x, x ∈ Q → liftZ cI x ∈ Blocks.Box c0 (20 * (S.toDomSeq).L ^ S.mM * (S.toDomSeq).L ^ j) := by
    intro x hx
    have := (mem_tcube_iff hM hR q 9 x).1 hx
    rw [hboxsz] at this
    exact this
  have hRM' : 21 * ((S.toDomSeq).L : ℝ) * ((S.toDomSeq).L : ℝ) ^ S.mM ≤ (S.toDomSeq).RM := hRM
  have hal : ∀ ν, (c0 ν + Blocks.half (S.toDomSeq).L (j + S.mM)) % ((S.toDomSeq).L ^ (j + S.mM) : ℤ) = 0 := by
    intro ν
    have := cubeC0_aligned hM hR q ν
    push_cast at this
    exact this
  have hLC := (S.toDomSeq).wide_class_lift20 hRM' hjk hal (hboxQ x0 hx0Q)
    (by rw [proj_liftZ]; exact hx0j) (by rw [proj_liftZ]; exact hx0j1)
  obtain ⟨i, hij, hji, hik, hLCi⟩ : ∃ i, i ≤ j ∧ j ≤ i + 1 ∧ i ≤ S.k ∧
      (S.toDomSeq).LiftCube S.mM i (20 * (S.toDomSeq).L * (S.toDomSeq).L ^ S.mM * (S.toDomSeq).L ^ i) c0
        (20 * (S.toDomSeq).L ^ S.mM * (S.toDomSeq).L ^ j) := by
    rcases hLC with h | ⟨h1, h⟩
    · exact ⟨j, le_rfl, by omega, hjk, h⟩
    · exact ⟨j - 1, by omega, by omega, by omega, h⟩
  obtain ⟨u, A, hu, hA, hdA, -⟩ := hreg i hik c0 _ hLCi (fun _ _ => Set.mem_univ _)
  have hbond : ∀ x μ, x ∈ Q → liftZ cI (x + unit _ μ) = liftZ cI x + Blocks.DomSeq.ez μ :=
    fun x μ hx => lift_bond hM hR q hT μ hx
  have hlayer : ∀ x ∈ Q, S.ef x ∈ S.Ω (j - 1) := by
    intro x hx
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, S.Ω_zero]; exact Set.mem_univ _
    · refine near_mem_prev hR hWc h0 ?_
      have : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((9 : ℕ) + 1 : ℝ) * sM S q.1 := hx
      exact this.trans_eq (by norm_num)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hLj : (S.L : ℝ) ^ j ≤ S.L * (S.L : ℝ) ^ (j - 1) := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; simp only [pow_zero, Nat.zero_sub, mul_one]; exact hL1
    · rw [← pow_succ']; exact le_of_eq (by congr 1; omega)
  set v : Site (SequenceAverages.N0 S) → GLN := fun x => if x ∈ Q then u (liftZ cI x) else 1 with hv
  set As : Fin 4 → Site (SequenceAverages.N0 S) → Mat :=
    fun μ x => if x ∈ Q ∧ x + unit _ μ ∈ Q then A μ (liftZ cI x) else 0 with hAs
  have hAmem : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → liftZ cI x + Blocks.DomSeq.ez μ ∈
      Blocks.Box c0 (20 * (S.toDomSeq).L ^ S.mM * (S.toDomSeq).L ^ j) := fun μ x hx hx' => by
    rw [← hbond x μ hx]; exact hboxQ _ hx'
  refine ⟨U0, A'', As, v, ?_, ?_, hA''c, fun μ x _ _ => hU μ x, ?_, ?_, ?_⟩
  · intro x
    simp only [hv]
    split_ifs with hx
    · exact hu _ (hboxQ x hx)
    · exact G.carrier.one_mem
  · intro μ x
    simp only [hAs]
    split_ifs with h
    · exact (hA μ _ (hboxQ x h.1) (hAmem μ x h.1 h.2)).1
    · exact G.zero_mem_lie
  · intro μ x hx hx'
    show v x * U0 μ x * (v (x + unit _ μ))⁻¹ = expU (Complex.I • As μ x)
    simp only [hv, hAs, if_pos hx, if_pos hx', if_pos (And.intro hx hx')]
    rw [hbond x μ hx]
    have h := (hA μ _ (hboxQ x hx) (hAmem μ x hx hx')).2.1
    rwa [proj_liftZ] at h
  · intro μ x hx hx'
    constructor
    · simp only [hAs, if_pos (And.intro hx hx')]
      refine wide_bnd1 hL1 hα0 hji ?_
      have h := (hA μ _ (hboxQ x hx) (hAmem μ x hx hx')).2.2
      push_cast at h
      exact h
    · have h := hA''v (j - 1) μ x (hlayer x hx) (hlayer _ hx')
      have hn := norm_nonneg (A'' μ x)
      calc (S.L : ℝ) ^ j * ‖A'' μ x‖ ≤ S.L * (S.L : ℝ) ^ (j - 1) * ‖A'' μ x‖ := mul_le_mul_of_nonneg_right hLj hn
        _ = S.L * ((S.L : ℝ) ^ (j - 1) * ‖A'' μ x‖) := by ring
        _ ≤ S.L * α₁ := mul_le_mul_of_nonneg_left h (by linarith)
        _ ≤ (S.L : ℝ) ^ 2 * α₁ := by
            have h2 : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right h2 hα₁
  · intro μ ν x hx hxν hxμ hxμν
    constructor
    · have hxμν' : x + unit _ μ + unit _ ν ∈ Q := hxμν
      simp only [hAs, if_pos (And.intro hx hxν), if_pos (And.intro hxμ hxμν')]
      rw [hbond x μ hx]
      refine wide_bnd2 hL1 hα0 hji ?_
      have hz := hboxQ x hx
      have hzμ := hAmem μ x hx hxμ
      have hzν := hAmem ν x hx hxν
      have hzμν : liftZ cI x + Blocks.DomSeq.ez μ + Blocks.DomSeq.ez ν ∈
          Blocks.Box c0 (20 * (S.toDomSeq).L ^ S.mM * (S.toDomSeq).L ^ j) := by
        rw [← hbond x μ hx, ← hbond _ ν hxμ]; exact hboxQ _ hxμν'
      have h := hdA μ ν _ hz hzμ hzν hzμν
      push_cast at h
      exact h
    · have h := hA''d (j - 1) μ ν x (hlayer x hx) (hlayer _ hxμ) (hlayer _ hxν) (hlayer _ hxμν)
      have hn := norm_nonneg (Ad (U0 μ x) (A'' ν (x + unit _ μ)) - A'' ν x)
      have hLj2 : ((S.L : ℝ) ^ j) ^ 2 ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (j - 1)) ^ 2 := by
        have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by positivity
        calc ((S.L : ℝ) ^ j) ^ 2 ≤ ((S.L : ℝ) * (S.L : ℝ) ^ (j - 1)) ^ 2 := pow_le_pow_left₀ h0 hLj 2
          _ = _ := by ring
      calc ((S.L : ℝ) ^ j) ^ 2 * ‖Ad (U0 μ x) (A'' ν (x + unit _ μ)) - A'' ν x‖ ≤
            (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (j - 1)) ^ 2 * ‖Ad (U0 μ x) (A'' ν (x + unit _ μ)) - A'' ν x‖ :=
            mul_le_mul_of_nonneg_right hLj2 hn
        _ = (S.L : ℝ) ^ 2 * (((S.L : ℝ) ^ (j - 1)) ^ 2 * ‖Ad (U0 μ x) (A'' ν (x + unit _ μ)) - A'' ν x‖) := by ring
        _ ≤ (S.L : ℝ) ^ 2 * α₁ := mul_le_mul_of_nonneg_left h (by positivity)

/-- `SmallOn` on a set gives `SmallOn` on its subsets. -/
lemma SmallOn.mono {G : GaugeGroup N} {S : SeqDom} {j : ℕ} {Q Q' : Set (Site (SequenceAverages.N0 S))} (hQ : Q ⊆ Q')
    {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ} (h : SmallOn G S j Q' U α α₁) : SmallOn G S j Q U α α₁ := by
  obtain ⟨U0, A'', A, v, hv, hA, hA'', hU, hg, hval, hdiff⟩ := h
  exact ⟨U0, A'', A, v, hv, hA, hA'', fun μ x hx hx' => hU μ x (hQ hx) (hQ hx'),
    fun μ x hx hx' => hg μ x (hQ hx) (hQ hx'), fun μ x hx hx' => hval μ x (hQ hx) (hQ hx'),
    fun μ ν x h1 h2 h3 h4 => hdiff μ ν x (hQ h1) (hQ h2) (hQ h3) (hQ h4)⟩

lemma tcube_mono (S : SeqDom) (j : ℕ) (c : Tor (ellT S.L S.mT)) {n n' : ℕ} (h : n ≤ n') :
    tcube S j c n ⊆ tcube S j c n' := fun x hx => by
  have hs := sM_pos (S := S) j
  have : ((n : ℝ) + 1) * sM S j ≤ ((n' : ℝ) + 1) * sM S j := by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    nlinarith
  exact le_trans hx this

set_option maxHeartbeats 12800000 in
/-- **`thm:walks`(i)–(iii) for `G'` of the fine model, from the regularity on the wide class** (`lem:walk-small`, under
`20Ma_k < ℓ_𝕋`): for `U₀` regular on the wide class with `α₀` and `𝐔 = e^{iA''}U₀` with `eq:regular-complex` (`α₁`),
when `20L^{m_M+3}α₀ + L²α₁ ≤ 1/32` and `18L²(20L^{m_M+3}α₀ + L²α₁) ≤ a`. -/
theorem walks_wide [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ mw : ℕ, ∃ C1 C2 : ℝ,
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → mw ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m0 ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → (S.toDomSeq).RegWide G S.mM U0 α₀ Set.univ →
        ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Mat), (∀ μ x, A'' μ x ∈ G.lieC) → ∀ α₁ : ℝ, 0 ≤ α₁ →
        (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
        (∀ i μ ν x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → S.ef (x + unit _ ν) ∈ S.Ω i →
          S.ef (x + unit _ μ + unit _ ν) ∈ S.Ω i →
          ((S.L : ℝ) ^ i) ^ 2 * ‖Ad (U0 μ x) (A'' ν (x + unit _ μ)) - A'' ν x‖ ≤ α₁) →
        ∀ U : Config N (SequenceAverages.N0 S), (∀ μ x, U μ x = expU (Complex.I • A'' μ x) * U0 μ x) →
        20 * (S.L : ℝ) ^ (S.mM + 3) * α₀ + (S.L : ℝ) ^ 2 * α₁ ≤ 1 / 32 →
        18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ (S.mM + 3) * α₀ + (S.L : ℝ) ^ 2 * α₁) ≤ a →
        (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
            IsUnit (DeltaC S U) ∧
              Ring.inverse (DeltaC S U) = ∑' n : ℕ, ∑ q₀, ∑ f : Fin n → (WalkBridge.toScales S hM hR).Idx,
                walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (List.ofFn f) ∧
              ‖Rp (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)‖ < 1 := by
  obtain ⟨m0, hm0, a, ha, mw, C1, C2, hT⟩ := walks_Gp_M G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, mw, C1, C2, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 hmw hTor he hm hRe hRM U0 α₀ hα0 hreg A'' hA''c α₁ hα₁ hA''v hA''d U hU hsum hsa hr1
  have hsm : ∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
      SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U (20 * (S.L : ℝ) ^ (S.mM + 3) * α₀)
        ((S.L : ℝ) ^ 2 * α₁) := fun q hq =>
    (walk_small hM hR hTor hRM hα0 hreg hA''c hα₁ hA''v hA''d U hU hq).mono (tcube_mono S _ _ (by norm_num))
  have hL0 : (0 : ℝ) ≤ S.L := by positivity
  obtain ⟨h1, h2, h3, h4, -⟩ := hT S hM hR hme heM hSL hM3 hmw he hm hRe U _ _ (by positivity) (by positivity)
    hsum hsa hsm hr1
  exact ⟨h1, h2, h3.trans_lt h4⟩

end WalkLocal
end CoreLean

end
