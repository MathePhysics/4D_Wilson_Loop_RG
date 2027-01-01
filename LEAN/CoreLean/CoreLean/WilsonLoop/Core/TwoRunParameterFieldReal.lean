module

public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.ParameterFieldReal
public import CoreLean.WilsonLoop.Core.TripleReal
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Lattice.GFieldLie

/-!
# The parameter field is real at real data, in a step of two runs

The function `𝓗(s; 𝔟)` of Core `def:parameter-operators`(ii) has values in `𝔤` when its operators
are real, its quadruple is a gauge field with a source in `𝔤`, and the data are in `𝔤` (Supplement
`prop:two-run-parameter-fields`, first assertion).  This is the form used in a step of two runs: it
asks for real operators at the quadruple and real averages on the rows of `Z(σ)`, where
`ParameterFamilies.solution_mem_lie` (Core `prop:parameter-field`(i)) asks for a real family
(`ParameterFamilies.IsReal`) and a pair function, and only for a pair which is real on `Y(σ)`.

## Main statements

* `ParameterFamilies.rowBox_subset_region`: the box of a layer bond which begins in `Z(σ)` lies in
  `Y(σ)`.
* `ParameterFamilies.solution_mem_lie_of_isRealRemainderAt`: the function `𝓗(s; 𝔟)` has values in
  `𝔤`.
* `TwoRunStep.exists_isRealRemainderAt_quadB`: the averages of run B are real on the rows of `Z(σ)`
  for a small curvature.

## Implementation notes

* `ParameterFamilies.solution_mem_lie_of_isRealRemainderAt` assumes that the averages at `U` are
  real on the rows of `Z(σ)` (`IsRealRemainderAt`).  The domains `𝔔_X` in
  `ParameterFamilies.IsDefinedAt` have a free constant and do not bound the curvature by a
  threshold for the logarithms.  In a step of two runs
  the bound `α` of the curvature of `U^B` gives the condition.

## References

* Supplement `prop:two-run-parameter-fields`; Core `prop:triple-fixed-points`,
  `prop:parameter-field`, `lem:real-walk-families`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  BlockFormDirichlet.LayerBump BlockHolonomies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The form of a real source at a gauge field has values in `𝔤`** (Supplement
`def:two-run-step`(ii)). -/
theorem IsRealSource.retainedTripleSource_mem_lie (hG : G.LieInput) {T : SeqDom} {Φ : Quad T N}
    (h : IsRealSource G Φ) (hU : LatticeKappa.IsGField G Φ.U) (μ x) :
    retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p) μ x ∈ G.lie :=
  hG.add_mem _ (hG.add_mem _ (Ds2_mem_lie hG hU h.K_mem μ x) _
    (hU.D0_mem_lie hG (a0 T) h.ψ_mem μ x)) _ (h.p_mem μ x)

namespace ParameterFamilies

variable {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))}
  {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}

/-- **The box of a layer bond which begins in `Z(σ)` lies in `Y(σ)`**: its scale is at most two more
than that of a cube `□` with `□̃⁹ ⊆ Y(σ)` whose enlargement `□̃⁴` contains the first end. -/
theorem rowBox_subset_region (h₃ : 3 ≤ T.mM) (hL : 12 ≤ T.L) {c : LBond T}
    (hc : c.1.2.1 ∈ ZSigma E.hD m n Yc σ) : rowBox T c ⊆ T.ef ⁻¹' region T m n Yc σ := by
  obtain ⟨q, hq, hqY, x, hx, hxc⟩ := hc
  obtain rfl : x = initialFine T c := emb_injective T.Lpos (SequenceAverages.N0_eq T)
    (hxc.trans (ef_initialFine T c).symm)
  have hx₀ : initialFine T c ∈ rowBox T c := by
    refine ⟨0, fun i ↦ ?_, (LatticePaths.ofs_zero _).symm⟩
    simp only [rowBoxLo, rowBoxHi, Pi.zero_apply]
    constructor <;> split_ifs <;> omega
  have h12 : 12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) := by
    have h : 12 * T.L ^ 2 ≤ T.L ^ T.mM :=
      calc 12 * T.L ^ 2 ≤ T.L * T.L ^ 2 := Nat.mul_le_mul_right _ hL
        _ = T.L ^ 3 := by ring
        _ ≤ T.L ^ T.mM := Nat.pow_le_pow_right T.Lpos h₃
    exact_mod_cast h
  have hRM : 4 * T.L ≤ T.R * T.L ^ T.mM := by
    have := Nat.mul_le_mul E.hR E.hM
    omega
  have hscale : c.scale ≤ q.1 + 2 := by
    have h₁ := (scale_of_enl E.hD hq (r := 4) (by have := E.hR; omega) (by have := E.hR; omega)
      hx).2
    have h₂ := (T.toDomSeq.mem_iff _ _).1 (T.mem_toDomSeq_Ω.2 (rowBox_mem_prev T hRM c hx₀))
    omega
  have hsp := (T.sp_mono hscale).trans_eq (sp_succ_succ q.1)
  have hq₀ := Lattices.sp_pos (k := T.k) T.Lpos (q.1 : ℕ)
  intro y hy
  refine hqY ?_
  change dist (T.ef y) (cubeC E.hM E.hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM T q.1
  have hx' : dist (T.ef (initialFine T c)) (cubeC E.hM E.hR (q := q)) ≤
      (((4 : ℕ) : ℝ) + 1) * sM T q.1 := hx
  have h₁ := rowBox_dist T c hy
  have h₂ := rowBox_dist T c hx₀
  have h₄ := dist_triangle (T.ef y) (T.ef (initialFine T c)) (cubeC E.hM E.hR (q := q))
  have h₅ := dist_triangle_right (T.ef y) (T.ef (initialFine T c)) (center T c)
  have h₆ : c.ac ≤ (T.L : ℝ) ^ 2 * sp T.L T.k q.1 := hsp
  have h₇ : 12 * ((T.L : ℝ) ^ 2 * sp T.L T.k q.1) ≤ sM T q.1 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h12 hq₀.le
  push_cast at hx' ⊢
  have h₈ : 0 ≤ sM T q.1 := by unfold sM; positivity
  linarith

/-- **The function `𝓗(s; 𝔟)` is real at real data** (Supplement `prop:two-run-parameter-fields`;
Core `prop:triple-fixed-points`, uniqueness): for real operators, a gauge field `U` with real
averages on the rows of `Z(σ)`, a real source and small data in `𝔤`. -/
theorem solution_mem_lie_of_isRealRemainderAt (h : E.IsDefinedAt Yc σ s Φ)
    (hop : E.IsRealAt Yc σ s Φ)
    (hU : LatticeKappa.IsGField G Φ.U) (hΦ : IsRealSource G Φ)
    (hav : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → IsRealRemainderAt T Φ.U c)
    {𝔟 : LBond T → Mat} (h𝔟 : E.IsSmallData Yc σ 1 𝔟)
    (hr : ∀ c, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c ∈ G.lie) (μ x) :
    (E.solution Yc σ s Φ 𝔟).val μ x ∈ G.lie := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  obtain ⟨-, -, -, -, -, -, -, -, hix, hx, -⟩ := hc h.adm fun c ↦ h.norm_lt c c.prop
  obtain ⟨B', c₄, κ₄, κ₄', C₇, ha₃, ha₅, h4, -, -, -, -, -, D, -, hFP⟩ := hix
  obtain ⟨hH₀, hf⟩ := hx (rowsOf _ 𝔟) (fun c ↦ h𝔟.mem c c.prop) (by simpa using h𝔟.le)
  have hJ := funext₂ fun μ x ↦ (hΦ.retainedTripleSource_mem_lie hG hU μ x).1
  have key := tripleSolCan_mem_lie hFP ha₅ (ha₃ ▸ h4) hU (fun c ↦ hav c c.prop)
    ⟨hop.lift, hop.lift₀, hop.green⟩ hJ (ν := rowsOf _ 𝔟) (fun c ↦ hr c c.prop)
    (hop.green _ (retainedTripleCompress_mem_lie hJ)) hH₀ hf μ x
  rw [← ha₃] at key
  exact key

end ParameterFamilies

namespace TwoRunStep

variable {ν : TwoRunNumbers}

/-- The layers of run B in the setting of a step have the scale at most `n + 1`. -/
theorem scale_le_succ (T : TwoRunStep hG ν) (c : LBond T.shift.fine) : c.scale ≤ T.n + 1 := by
  by_contra! hn
  have hc := T.shift.fine.Ω_anti hn (center_mem_layer T.shift.fine c)
  change center T.shift.fine c ∈ T.A.Ω (T.n + 1) at hc
  rw [T.Ω_succ_eq] at hc
  exact hc

variable (hG ν) in
/-- **The averages of run B are real on the rows of `Z(σ)`** when the bound `α` of the curvature of
`U^B` is small (Core `lem:real-walk-families`(ii); Supplement `def:two-run-step`(ii)). -/
theorem exists_isRealRemainderAt_quadB :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ b : LBond T.shift.fine, b.1.2.1 ∈ T.zB Yc σ →
        IsRealRemainderAt T.shift.fine T.quadB.U b := by
  by_cases hL : 3 ≤ ν.L
  swap
  · exact ⟨1, one_pos, fun T ↦ absurd (T.L_eq ▸ T.A.three_le_L) hL⟩
  obtain ⟨c, hc, H⟩ := exists_isRealRemainderAt N ν.L hL
  refine ⟨c, hc, fun T hT Yc σ s hs b hb ↦ H T.shift.fine T.L_eq _
    (fun μ x ↦ G.unitary _ (T.gauge μ x)) b fun _ μ μ' x hx ↦ ?_⟩
  have hsub : rowBox T.shift.fine b ⊆ T.shift.fine.ef ⁻¹' T.Y := fun y hy ↦ by
    have := ParameterFamilies.rowBox_subset_region T.termsB.three_le T.twelve_le_L hb hy
    rw [region_fine_succ] at this
    exact hs.region_subset this
  refine (T.curvature μ μ' x ⟨hsub hx.1, hsub hx.2.1, hsub hx.2.2.1, hsub hx.2.2.2⟩).trans ?_
  have hsp : sp T.shift.fine.L T.shift.fine.k (b.scale - 1) ≤ sp T.A.L T.A.k T.n := by
    rw [← SeqDom.sp_shift T.A T.n]
    exact T.shift.fine.sp_mono (by have := T.scale_le_succ b; omega)
  have h₀ := Lattices.sp_pos (k := T.shift.fine.k) T.shift.fine.Lpos (b.scale - 1)
  have ha := (a0_pos T.shift.fine).le
  gcongr
  exact div_nonneg ha T.spacing_pos.le

end TwoRunStep

end CoreLean.WilsonLoop
