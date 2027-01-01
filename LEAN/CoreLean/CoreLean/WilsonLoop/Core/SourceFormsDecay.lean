module

public import CoreLean.ParamBackground
public import CoreLean.ParamFieldI
public import CoreLean.WilsonLoop.Core.BoundaryFieldDecay
public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.ChainSecondEntry
public import CoreLean.WilsonLoop.Core.ParameterFamilySource
public import CoreLean.WilsonLoop.Core.SourceBlockNorm

/-!
# The decay of the source term of a source with bounded forms

The last step of the proof of Core `lem:cut-source-size`: a source `𝔧` which has forms `(K, ψ, p)`
over the configuration of the frame, whose five numbers in the units of the sites are at most `γ'`
and which vanish outside a set `S` of sites of `Z(σ)`, gives a source term `G̃(s)𝔧` with
`‖G̃(s)𝔧‖_{y,β} ≤ C₁₉ (5 + 2τ) L^{2+β} e^{16κ} γ' e^{-δ₅d(y, S)}`.  It joins
`prop:parameter-field`(viii) to the numbers `eq:local-divergence-size` in which the Core states the
sizes of the forms.

## Main definitions

* `ParameterFamilies.sourceConst`: the constant `C₁₉ (5 + 2τ) L^{2+β}`, with the bound
  `τ = e^{16L²c_□}` of the transports in an admissible quadruple.

## Main statements

* `ParameterFamilies.IsDefinedAt.window`: near a site of `Z(σ)` the enlarged blocks lie well inside
  `Y(σ)`, and the transports of the configuration are bounded there.
* `DomainSeq.decaysFrom_cubeForce`: the decay of the source term.

## Implementation notes

* The forms of the source are data of their own.  They are not the entries `(K, ψ, p)` of the
  frame, which are forms of the second entry of the pair at which the operators are formed.
* The Core asks that `S` lies in `Z(σ)`, and this is used: it is where the configuration of an
  admissible quadruple is controlled.

## References

* Core `lem:cut-source-size`, "The bound"; `prop:parameter-field`(viii),
  `eq:parameter-source-operators`, `eq:cut-source-supposition`, `eq:local-divergence-size`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField SeqDom SequenceAverages SequenceIndex Transports WalkBridge
  WalkLocal WalkFamilies

/-! ### The windows near `Z(σ)` -/

namespace ParameterFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}

/-- **The constant of the source term of a source with bounded forms** (Core `lem:cut-source-size`,
"The bound"): `C₁₉ (5 + 2e^{16L²c_□}) L^{2+β}`.  Besides `L`, `G` and `β`, the choice
of `c_□` also depends on the walk exponent. -/
def sourceConst (E : ParameterFamilies T hG m n κ) : ℝ :=
  E.C₁₉ * ((5 + 2 * Real.exp (16 * (T.L : ℝ) ^ 2 * E.ccube)) * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ E.β)

variable {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}

theorem sourceConst_nonneg : 0 ≤ E.sourceConst := by
  have := E.hC
  unfold sourceConst
  positivity

/-- **The enlarged blocks near `Z(σ)`** (Core, the proof of `prop:parameter-field`, "The triple",
from upstream's `window_cube` and `window_transport2`): if `Δ̃(y)` meets `Z(σ)`, the sites within
`3a_y` of `y` lie in the enlargement `□̃⁹ ⊆ Y(σ)` of a cube of the walks, and the transports of the configuration of an admissible quadruple
between sites of `Δ̃(y)` are bounded by `e^{16L²c_□}`. -/
theorem IsDefinedAt.window (h : E.IsDefinedAt Yc σ s Φ) (hL : 12 ≤ T.L) (hM : 3 ≤ T.mM) {y : Bp T}
    {z₀ : Site (SequenceAverages.N0 T)} (hz₀ : T.ef z₀ ∈ ZSigma E.hD m n Yc σ)
    (hy : z₀ ∈ blockTilde y) :
    (∃ q : WalkFamilies.Cube T E.hM E.hR, (toDomainsDirichlet T E.hM E.hR E.hD).InD q ∧ enl q 9 ⊆ YSigma (S := T) m n Yc σ ∧
      ∀ z, Blocks.dinf z y.1 < 3 * T.L ^ T.toDomSeq.sc y.1 → z ∈ enl q 9) ∧
      ∀ x ∈ blockTilde y, ∀ x' ∈ blockTilde y, ∀ q, IsShortest x x' q →
        ∀ Z : Matrix (Fin N) (Fin N) ℂ,
          ‖Ad (Φ.U.hol q) Z‖ ≤ Real.exp (16 * (T.L : ℝ) ^ 2 * E.ccube) * ‖Z‖ := by
  have hL₁ : (12 : ℝ) ≤ T.L := by exact_mod_cast hL
  have h12 : 12 * (T.L : ℝ) ^ 2 ≤ ((T.L ^ T.mM : ℕ) : ℝ) := by
    push_cast
    calc 12 * (T.L : ℝ) ^ 2 ≤ T.L * (T.L : ℝ) ^ 2 := by gcongr
      _ = (T.L : ℝ) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hM
  have h10 : 10 < T.L ^ T.mT := by
    have := E.hM.trans (Nat.pow_le_pow_right T.Lpos T.mM_le)
    omega
  have hcomm {x : Site (SequenceAverages.N0 T)} (hx : x ∈ blockTilde y) :
      Blocks.dinf y.1 x < T.L ^ T.toDomSeq.sc y.1 := by
    rw [Blocks.dinf_comm]
    exact hx
  have hz : T.ef z₀ ∈ retainedTripleSetEnlargement (ZSigma E.hD m n Yc σ) :=
    ⟨_, hz₀, by
      rw [dist_self]
      exact mul_nonneg (by norm_num) (SeqDom.sp_pos (k := T.k) T.Lpos _).le⟩
  obtain ⟨q, hq, hY, hsy, hwin⟩ := window_cube E.hD E.hR h12 y hz (hcomm hy)
  have hy₅ : y.1 ∈ enl q 5 := hwin y.1 (by
    rw [RetainedUnit.dinf_self_zero]
    exact pow_pos T.Lpos _)
  have hc₀ : 0 ≤ E.ccube := by
    obtain ⟨-, hv⟩ := h.adm q 0 hq (Nat.zero_le _) (by simpa using hY)
    simp only [QvT, ite_true, Set.mem_ofPred_eq] at hv
    obtain ⟨⟨α, α₁, hα, hα₁, hlt, -⟩, -⟩ := hv
    linarith
  refine ⟨⟨q, hq, hY, fun z hzy ↦ ?_⟩, fun x hx x' hx' p hp ↦ (window_transport2 E.hD h12 h10 hc₀ h.adm hq hY
    y hy₅ hsy x x' p (hcomm hx) (hcomm hx') hp).2⟩
  -- the sites within `3a_y` of `y` lie in the enlarged cube
  have hs₀ : 0 < sp T.L T.k q.1 := SeqDom.sp_pos (k := T.k) T.Lpos _
  have hsM : sM T q.1 = ((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k q.1 := rfl
  have hd : dist (T.ef z) (T.ef y.1) ≤ 3 * ((T.L : ℝ) ^ 2 * sp T.L T.k q.1) := by
    rw [dist_eq_norm, norm_emb_sub T.Lpos (SequenceAverages.N0_eq T)]
    have h₁ : (Blocks.dinf z y.1 : ℝ) ≤ 3 * (T.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
      calc (Blocks.dinf z y.1 : ℝ) ≤ 3 * (T.L : ℝ) ^ T.toDomSeq.sc y.1 := by exact_mod_cast hzy.le
        _ ≤ _ := by
          gcongr
          linarith
    calc _ ≤ 3 * (T.L : ℝ) ^ ((q.1 : ℕ) + 2) * eta T.L T.k :=
          mul_le_mul_of_nonneg_right h₁ (eta_pos (k := T.k) T.Lpos).le
      _ = _ := by
        unfold sp
        ring
  have hy₆ : dist (T.ef y.1) (cubeC E.hM E.hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM T q.1 := hy₅
  have h₂ : 12 * ((T.L : ℝ) ^ 2 * sp T.L T.k q.1) ≤ sM T q.1 := by
    rw [hsM, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h12 hs₀.le
  have h₃ : 0 < (T.L : ℝ) ^ 2 * sp T.L T.k q.1 := by positivity
  have := dist_triangle (T.ef z) (T.ef y.1) (cubeC E.hM E.hR (q := q))
  change dist (T.ef z) (cubeC E.hM E.hR (q := q)) ≤ ((9 : ℕ) + 1 : ℝ) * sM T q.1
  push_cast at hy₆ ⊢
  linarith

end ParameterFamilies

/-! ### The source term on the cubes -/

namespace DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx}
  {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size}

variable (E A₀ s) in
/-- **The sites of `Z(σ)`** of a field on the cubes (Core `def:parameter-operators`(i)): those in
the enlargement `□̃⁴` of a cube `□` of the walks with `□̃⁹` in the cubes of the field. -/
def cubeCore : Finset (Site C.size) := by
  classical
  exact univ.filter fun x ↦ D.toSeqDom.ef (x.cast D.size_eq_N0) ∈
    ZSigma E.hD C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))

theorem mem_cubeCore {x : Site C.size} : x ∈ cubeCore E A₀ s ↔
    D.toSeqDom.ef (x.cast D.size_eq_N0) ∈
      ZSigma E.hD C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) := by
  simp [cubeCore]

variable (E A₀ s) in
/-- **A set of sites contains the walk cubes which a field on the cubes reads** (Core, the convention after `def:chain-fields`: "all enlarged walk cubes with their incident plaquettes lie in `W`"): the enlargements `□̃⁹` in the cubes of the field, of the cubes `□` of the walks. -/
def ContainsWalkCubes (X : Finset (Site C.size)) : Prop :=
  ∀ q : WalkFamilies.Cube D.toSeqDom E.hM E.hR, (toDomainsDirichlet D.toSeqDom E.hM E.hR E.hD).InD q →
    enl q 9 ⊆ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) → enl q 9 ⊆ {x | x.cast D.size_eq_N0.symm ∈ X}

/-- The cubes of the field contain the walk cubes. -/
theorem containsWalkCubes_unionSites : ContainsWalkCubes E A₀ s ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)) := fun q _ hq x hx ↦ by
  have h := hq hx
  rw [ySigma_torusRegion (D := D) (A₀ := A₀) (s := s)] at h
  simpa using h

/-- **The source term of a source with bounded forms** (Core `lem:cut-source-size`, "The bound", by
the first bound of `eq:parameter-source-operators`).  Let the source `Ad_g⁻¹𝔧` in the frame `F` with
the gauge transformation `g` have forms `(K, ψ, p)` over the configuration of the frame at the
interior bonds of the cubes of the field, which vanish outside a set `𝒩` of sites of `Z(σ)`, and
whose five numbers `eq:local-divergence-size`, formed at each site with the unit of its layer, are
at most `γ'` on a set `X` which contains the walk cubes.  Then `‖G̃(s) Ad_g⁻¹𝔧‖_{y,β} ≤ C e^{16κ} γ' e^{-δ₅d(y, 𝒩)}`, with `δ₅ = θ/2` and the
constant `C = ParameterFamilies.sourceConst`.  The values of the forms need not lie in `𝔤ᶜ`: only
the equation of the second entry is used. -/
theorem decaysFrom_cubeForce (hE : E.ReadsCurrent) (hL : 12 ≤ C.L)
    (h : D.IsCubeFieldDefined E A₀ s F B) {H : SecondEntryForms N C.size} {γ' : ℝ} (hγ' : 0 ≤ γ')
    {𝒩 : Finset (Site C.size)} (h𝒩 : 𝒩 ⊆ cubeCore E A₀ s)
    (hH : ∀ b ∈ innerBondsIn ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)),
      AdF1 F.gauge⁻¹ 𝔧 b.1 b.2 = H.secondEntry (C.spacing 0 : ℂ) F.config b.1 b.2)
    {X : Finset (Site C.size)} (hX : ContainsWalkCubes E A₀ s X) (hs : H.IsOfUnitSizeOn D F.config X E.β γ')
    (h₀ : ∀ x ∉ 𝒩, (∀ μ ν, H.K μ ν x = 0) ∧ H.ψ x = 0 ∧ ∀ μ, H.p μ x = 0) :
    D.DecaysFrom 𝒩 (F.config.cast D.size_eq_N0) E.β (E.θ / 2)
      (E.sourceConst * Real.exp (16 * κ) * γ') (D.cubeForce E A₀ s F 𝔧) := by
  have hE₀ := D.size_eq_N0
  have hd := h.isDefinedAt
  have hY := ySigma_torusRegion (D := D) (A₀ := A₀) (s := s)
  set τ := Real.exp (16 * (C.L : ℝ) ^ 2 * E.ccube) with hτ
  set c := (5 + 2 * τ) * (C.L : ℝ) ^ 2 * (C.L : ℝ) ^ E.β with hc
  have hc₀ : 0 ≤ c := by positivity
  set 𝔰 := ((H.cast hE₀).K, (H.cast hE₀).ψ, (H.cast hE₀).p) with h𝔰
  have hoff : ∀ x ∉ {x | x.cast hE₀.symm ∈ 𝒩},
      (∀ μ ν, 𝔰.1 μ ν x = 0) ∧ 𝔰.2.1 x = 0 ∧ ∀ μ, 𝔰.2.2 μ x = 0 := fun x hx ↦ by
    obtain ⟨x, rfl⟩ := Site.cast_surjective hE₀ x
    have := h₀ x (by simpa using hx)
    simpa [h𝔰] using this
  intro y t ht
  -- the forms of the source at the interior bonds
  have hj : ∀ μ x, IsInteriorBond D.toSeqDom (YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s))) μ x →
      AdF1 (F.toGauge D)⁻¹ (Form1.cast hE₀ 𝔧) μ x = fSource (F.toQuad D).U 𝔰 μ x := fun μ x hx ↦ by
    rw [hY] at hx
    have hb := mem_innerBondsIn_of_isInteriorBond hx
    obtain ⟨x, rfl⟩ := Site.cast_surjective hE₀ x
    rw [Site.cast_cast_symm] at hb
    rw [← PairFrame.cast_AdF1_gauge_inv, Form1.cast_apply_cast]
    refine (hH _ hb).trans ?_
    have ha : PairConcrete.aC D.toSeqDom = (C.spacing 0 : ℂ) := by
      rw [PairConcrete.aC, D.a0_toSeqDom]
    have hJ : fSource (F.config.cast hE₀) 𝔰 = (H.cast hE₀).secondEntry (C.spacing 0 : ℂ)
        (F.config.cast hE₀) := by
      rw [← ha]
      exact fSource_second (.ofForms (F.config.cast hE₀) (H.cast hE₀))
    exact ((congrFun (congrFun hJ μ) _).trans
      (H.secondEntry_cast_apply_cast hE₀ _ F.config μ x)).symm
  -- the block norms
  have hblk (y : Bp D.toSeqDom) : (a0 D.toSeqDom * aB D.toSeqDom y) ^ 3 *
      (divKind (N := N) (S := D.toSeqDom) E.β).blk (F.toQuad D).U 𝔰 y ≤ c * γ' := by
    by_cases hy : ∃ z₀ : Site C.size, z₀ ∈ 𝒩 ∧ z₀.cast hE₀ ∈ blockTilde y
    · obtain ⟨z₀, hz₀, hzy⟩ := hy
      obtain ⟨⟨q, hq, hqY, h₁⟩, h₂⟩ := hd.window hL hE.three_le (mem_cubeCore.1 (h𝒩 hz₀)) hzy
      refine hs.pow_mul_divKind_blk_le ?_ E.hβ hγ' (Real.exp_pos _).le (fun z hz ↦ ?_) h₂
      · exact L_le_RM E.hR
      · simpa using hX q hq hqY (h₁ _ hz)
    · rw [divKind_blk_eq_zero E.β _ 𝔰 y fun x hx ↦ hoff x fun hx' ↦ hy ⟨x.cast hE₀.symm, hx', by
        rw [Site.cast_cast_symm]
        exact hx.elim id fun hx ↦ blockOf_sub_tilde y hx⟩, mul_zero]
      positivity
  have hθ : 0 ≤ E.θ / 2 := by linarith [E.hθ]
  have key := hE.yNorm_force_le hd hj (mul_nonneg hc₀ hγ') hoff hblk y (le_max_right t 0)
    fun x hx ↦ max_le (by simpa using ht _ hx) (dF_nonneg _ _ _)
  refine key.trans ?_
  have h₁ : E.C₁₉ * Real.exp (16 * κ) * (c * γ') = E.sourceConst * Real.exp (16 * κ) * γ' := by
    change _ = E.C₁₉ * ((5 + 2 * Real.exp (16 * (C.L : ℝ) ^ 2 * E.ccube)) * (C.L : ℝ) ^ 2 *
      (C.L : ℝ) ^ E.β) * Real.exp (16 * κ) * γ'
    ring
  rw [h₁]
  have := E.sourceConst_nonneg
  gcongr
  exact le_max_left t 0

end DomainSeq

end CoreLean.WilsonLoop
