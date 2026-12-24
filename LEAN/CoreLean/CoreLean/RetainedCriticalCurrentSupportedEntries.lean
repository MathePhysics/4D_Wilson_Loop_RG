module

public import CoreLean.RetainedCriticalCurrentSupportedRows

@[expose] public section

/-! Estimates for the actual retained entries of the critical-current inverse. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths
  BlockFormDirichlet LayerBump SFBounds BlockHolonomies RelativeAverage
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))
local notation "Q[" V "]" => Qseq S (fun _ => True) logUnit V
abbrev averagingBox (c : LBond S) := Xc S c.scale (initialFine S c) c.val.2.2
local notation "Box[" c "]" => averagingBox S c

private theorem ad_isometry_of_mem {A : GLN} (hA : A ∈ G.carrier) (Z : Mat) :
    ‖Ad A Z‖ = ‖Z‖ := SupportCont.opNorm_Ad_unitary (G.unitary _ hA) Z

private theorem ad_triangle_of_mem {A : GLN} (hA : A ∈ G.carrier) (X Y Z : Mat) :
    ‖Ad A X - Z‖ ≤ ‖X - Y‖ + ‖Ad A Y - Z‖ := by
  calc
    _ = ‖Ad A (X - Y) + (Ad A Y - Z)‖ := by rw [Ad_sub]; abel_nf
    _ ≤ _ := by
      simpa only [ad_isometry_of_mem hA] using norm_add_le (Ad A (X - Y)) (Ad A Y - Z)

private theorem ad_inverse_diff_of_mem {A : GLN} (hA : A ∈ G.carrier) (Z : Mat) :
    ‖Ad A⁻¹ Z - Z‖ = ‖Ad A Z - Z‖ := by
  have he : Ad A⁻¹ Z - Z = Ad A⁻¹ (Z - Ad A Z) := by
    rw [Ad_sub, ← Ad_mul, inv_mul_cancel, Ad_one]
  rw [he, ad_isometry_of_mem (G.carrier.inv_mem hA), norm_sub_rev]

private theorem currentRow_path_ad_bound (V : Cfg) (hV : LatticeKappa.IsGField G V)
    (c : LBond S) {s x : Fine} (hs : s ∈ Box[c]) (hx : x ∈ Box[c])
    {ε : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ 1 / 32)
    (hlogs : ∀ d : Bond (SequenceAverages.N0 S), d.site ∈ Box[c] → d.plus ∈ Box[c] →
      ∃ X : Mat, V.val d = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ)^c.scale)⁻¹)
    (Z : Mat) :
    ‖Ad (V.hol (currentRowPath S x s)) Z - Z‖ ≤ 48 * ε * ‖Z‖ := by
  let r := (S.L : ℝ)^c.scale
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hr : 0 < r := pow_pos hL _
  have hr₁ : 1 ≤ r := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hδ : ε * r⁻¹ ≤ 1 / 32 :=
    (mul_le_of_le_one_right hε (inv_le_one_of_one_le₀ hr₁)).trans hle
  have he := norm_Ad_hol_sub_le S V hV hδ Z (currentRowPath S x s) fun d hd =>
    have hm := currentRow_path_mem S c hx hs hd
    hlogs d hm.1 hm.2
  have hlen : ((currentRowPath S x s).length : ℝ) ≤ 8 * r := by
    dsimp [r]
    exact_mod_cast currentRow_path_length S c hx hs
  refine he.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans (le_of_eq ?_))
  field_simp
  <;> ring

-- Compare the two row gauges along one connecting path in their intersection.
private theorem currentRow_transport_reference
    (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (b c : LBond S) (hb : 0 < b.scale) (hs : c.scale = b.scale)
    (u v : Fine → GLN) (hu : ∀ x, u x ∈ G.carrier) (hv : ∀ x, v x ∈ G.carrier)
    (huv : c = b → u = v)
    {ε : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ 1 / 32)
    (hlogs₁ : ∀ d : Bond (SequenceAverages.N0 S), d.site ∈ Box[b] → d.plus ∈ Box[b] →
      ∃ X : Mat, (U.gauge u).val d = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ)^b.scale)⁻¹)
    (hlogs₂ : ∀ d : Bond (SequenceAverages.N0 S), d.site ∈ Box[c] → d.plus ∈ Box[c] →
      ∃ X : Mat, (U.gauge v).val d = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ)^c.scale)⁻¹) :
    ∃ T : GLN, (c = b → T = 1) ∧
      ∀ (Z : Mat) (e : Fine × Fin 4), e ∈ Bq S b.scale (initialFine S b) b.val.2.2 →
        coefficient S c e.2 e.1 ≠ 0 →
        ‖Ad ((U.gauge u).hol (transportPath S c e.1)) Z - Ad T Z‖ ≤ 132 * ε * ‖Z‖ := by
  classical
  by_cases hex : ∃ e ∈ Bq S b.scale (initialFine S b) b.val.2.2,
      coefficient S c e.2 e.1 ≠ 0
  · obtain ⟨e₀, he₀, he₀'⟩ := hex
    let H (x : Fine) := u x * (v x)⁻¹
    let y := initialFine S c
    let s := e₀.1
    let T := H s * (H y)⁻¹
    have hH (x : Fine) : H x ∈ G.carrier := G.carrier.mul_mem (hu x) (G.carrier.inv_mem (hv x))
    have hUu : LatticeKappa.IsGField G (U.gauge u) := fun i x =>
      G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hU i x)) (G.carrier.inv_mem (hu (x + unit _ i)))
    have hUv : LatticeKappa.IsGField G (U.gauge v) := fun i x =>
      G.carrier.mul_mem (G.carrier.mul_mem (hv x) (hU i x)) (G.carrier.inv_mem (hv (x + unit _ i)))
    refine ⟨T, fun h => ?_, ?_⟩
    · simp [T, H, huv h]
    intro Z e he hz
    let x := e.1
    let γ := currentRowPath S x s
    let η := transportPath S c x
    let P := (U.gauge u).hol γ
    let R := (U.gauge v).hol γ
    let V := (U.gauge v).hol η
    let Z' := Ad (H y)⁻¹ Z
    have hP : P ∈ G.carrier := hUu.hol_mem _
    have hR : R ∈ G.carrier := hUv.hol_mem _
    have hb₀ : s ∈ Box[b] := (Finset.mem_filter.mp he₀).2.1
    have hb₁ : x ∈ Box[b] := (Finset.mem_filter.mp he).2.1
    have hc₀ : s ∈ Box[c] := coefficient_mem_currentRow S c (hs ▸ hb).ne' he₀'
    have hc₁ : x ∈ Box[c] := coefficient_mem_currentRow S c (hs ▸ hb).ne' hz
    have hRsmall := currentRow_path_ad_bound S (U.gauge v) hUv c hc₀ hc₁ hε hle hlogs₂ Z'
    have hPsmall := currentRow_path_ad_bound S (U.gauge u) hUu b hb₀ hb₁ hε hle hlogs₁ (Ad (H s) Z')
    have hVsmall := transportPath_Ad_sub_le S (U.gauge v) hUv hε hle c (hs ▸ hb) hz (fun d hd =>
      have h := currentRow_transport_mem S c hc₁ hd
      hlogs₂ d h.1 h.2) Z'
    have hγ := currentRow_path_endpoints S x s
    have hη : Chain x η ∧ endpt x η = y := transportPath_endpoints S c x
    have hprod : (U.gauge u).hol η = P * H s * R⁻¹ * V * (H y)⁻¹ := by
      dsimp only [P, R, V, H]
      rw [RegularAverages.hol_gauge U u γ x hγ.1, hγ.2,
        RegularAverages.hol_gauge U v γ x hγ.1, hγ.2,
        RegularAverages.hol_gauge U u η x hη.1, hη.2,
        RegularAverages.hol_gauge U v η x hη.1, hη.2]
      group
    change ‖Ad ((U.gauge u).hol η) Z - Ad T Z‖ ≤ _
    rw [hprod]
    simp only [Ad_mul, T]
    change ‖Ad P (Ad (H s) (Ad R⁻¹ (Ad V Z'))) - Ad (H s) Z'‖ ≤ _
    calc
      _ ≤ ‖Ad (H s) (Ad R⁻¹ (Ad V Z')) - Ad (H s) Z'‖ +
          ‖Ad P (Ad (H s) Z') - Ad (H s) Z'‖ := ad_triangle_of_mem hP _ _ _
      _ = ‖Ad R⁻¹ (Ad V Z') - Z'‖ + ‖Ad P (Ad (H s) Z') - Ad (H s) Z'‖ := by
        rw [← Ad_sub, ad_isometry_of_mem (hH s)]
      _ ≤ (‖Ad V Z' - Z'‖ + ‖Ad R⁻¹ Z' - Z'‖) +
          48 * ε * ‖Ad (H s) Z'‖ :=
        add_le_add (ad_triangle_of_mem (G.carrier.inv_mem hR) _ _ _) hPsmall
      _ ≤ (36 * ε * ‖Z'‖ + 48 * ε * ‖Z'‖) + 48 * ε * ‖Z'‖ := by
        rw [ad_inverse_diff_of_mem hR, ad_isometry_of_mem (hH s)]
        exact add_le_add (add_le_add hVsmall hRsmall) le_rfl
      _ = _ := by
        rw [show ‖Z'‖ = ‖Z‖ from ad_isometry_of_mem (G.carrier.inv_mem (hH y)) Z]
        ring
  · exact ⟨1, fun _ => rfl, fun _ e he hz => (hex ⟨e, he, hz⟩).elim⟩

/-- Two retained rows of the same positive scale need small links only in
their own endpoint blocks. The fixed comparison transport is obtained from
the intersection of those blocks. -/
theorem supportedSameScaleEntry_bound
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (b c : LBond S) (hb : 0 < b.scale) (hs : c.scale = b.scale)
    (u v : Fine → GLN) (hu : ∀ x, u x ∈ G.carrier) (hv : ∀ x, v x ∈ G.carrier)
    (huv : c = b → u = v)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hle : ε ≤ 1 / 32)
    (hlogs₁ : ∀ d : Bond (SequenceAverages.N0 S), d.site ∈ Box[b] → d.plus ∈ Box[b] →
      ∃ X : Mat, (U.gauge u).val d = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ)^b.scale)⁻¹)
    (hlogs₂ : ∀ d : Bond (SequenceAverages.N0 S), d.site ∈ Box[c] → d.plus ∈ Box[c] →
      ∃ X : Mat, (U.gauge v).val d = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ)^c.scale)⁻¹)
    (hdiff : ∀ A : Form, ‖Q[U.gauge u] A b - Q[oneC] A b‖ ≤
      C * ε * (((S.L : ℝ)^b.scale)^4)⁻¹ * ∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖A e.2 e.1‖)
    (hcov : ∀ A : Form, Q[U.gauge u] (AdF1 u A) b = Ad (u (initialFine S b)) (Q[U] A b))
    (Z : Mat) :
    ‖sameScaleEntry S U b c Z‖ ≤ (C + 264) * ε * 1280 * ‖Z‖ := by
  obtain ⟨T, hT, hpath⟩ :=
    currentRow_transport_reference S U hU b c hb hs u v hu hv huv hε hle hlogs₁ hlogs₂
  have hUu : LatticeKappa.IsGField G (U.gauge u) := fun i x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hU i x)) (G.carrier.inv_mem (hu (x + unit _ i)))
  let Y := Ad (u (initialFine S c)) Z
  have hq : ∀ A : Form,
      ‖Qat S (U.gauge u) A (rowIndex S b) - Qat S oneC A (rowIndex S b)‖ ≤
        C * ε * (((S.L : ℝ)^b.scale)^4)⁻¹ * ∑ e ∈ Bq S b.scale (initialFine S b) b.val.2.2, ‖A e.2 e.1‖ := by
    intro A
    simpa only [qseq_rowIndex S (U.gauge u) A b, qseq_rowIndex S oneC A b] using hdiff A
  have h := sameScaleEntry_bound_of_reference S hn (U.gauge u) hUu b c hs hC hε
    (K := 132) (by norm_num) hq T hT Y (hpath Y)
  rw [show Y = Ad (u (initialFine S c)) Z from rfl,
    sameScaleEntry_gauge_of_average S U u b c hcov,
    ad_isometry_of_mem (hu (initialFine S b)), ad_isometry_of_mem (hu (initialFine S c))] at h
  norm_num at h
  exact h

end

end CoreLean.RetainedVariational
