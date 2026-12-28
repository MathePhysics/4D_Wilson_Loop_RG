/-
The terms `𝖤^d(X; ·)` and `𝖹(X; ·)` of `lem:pair-terms` for a step (BALABAN_CORE.tex, proof of `thm:small-field-step`,
"the new family"): the determinant of `Γ_S^{-1/2}` and the Jacobian of the averages.

* `FluctStep.pset`, `FluctStep.det`: the setting and the walk family `log(Γ_S/γ_r)` of `lem:pair-terms` at the step, with
  `κ₁ = (23/20)κ + 2` and `S = 𝖻^*(Λ)`; the threshold `2^{14}(κ₁ + 1) ≤ δ_ILM/8` is the first one of `eq:activity-conditions`;
* `FluctStep.space_sub`: the space `𝔘^c_{n+1}(X; α'₀, α'₁)` lies in the space `𝔓_X` of `lem:pair-terms`;
* `FluctStep.Ed`, `FluctStep.Zd`, `det_terms`: the two terms (`𝖤^d` extended to the transforms of the pairs of `𝔓_X`) are holomorphic on the space, invariant under the gauge
  transformations, and bounded by `C_dete^{-(23/20)κd_{n+1}(X)}` and `22d(M+1)⁴`, and `𝖹(X; ·) = 0` for `d_{n+1}(X) > 15`.
-/
module

public import CoreLean.RegularTermsMono
public import CoreLean.PairManifoldHolo
public import CoreLean.StepActRepHolo

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra ActStep

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

/-- The index set of the family of `log(Γ_S/γ_r)` of a step. -/
def IL (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :=
  IdxOf (stωL hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb)

/-- The walks of the family of `log(Γ_S/γ_r)` of a step. -/
def ωL (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) : A.IL Sb → RWalk A.hD F.RW :=
  stωL hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb

/-- The terms of the family of `log(Γ_S/γ_r)` of a step. -/
def KL (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    A.IL Sb → Quad (TT) N → (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) :=
  stKL hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU F.γr Sb

end ActStep

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)

/-- **The setting of `lem:pair-terms` at the step.** -/
def pset (Br : ℝ) (hBr : 1 ≤ Br) : PairTerms.Setting where
  S := 𝒢.S
  n := n
  hL := (by norm_num : 28 ≤ 49).trans X.L49
  hn := 𝒢.step.lt_k
  hΩ := 𝒢.step.empty (n + 2) (by omega)
  mw := 𝔫.mw
  RW := 𝔫.F.RW
  hmw := X.hmw
  hMw := X.A.size
  hC := X.hC
  hM := X.A.hM
  hR := X.A.hR
  ΩD := 𝒢.ΩD
  hWd := 𝒢.isWide
  hD := X.A.hD
  ccube := 𝔫.F.ccube
  cE := 𝔫.F.cE
  cGam := 𝔫.F.cGam
  cGam' := 𝔫.F.cGam'
  γ := 𝔫.γ
  β := 𝔫.F.β
  βd := ν.βd
  RX := 𝔫.F.RX
  hcGam' := X.dom.1
  hcGam := X.dom.2.1
  hcE := X.dom.2.2.1
  hcc := X.dom.2.2.2.1
  hc48 := X.dom.2.2.2.2.1
  hγ := X.dom.2.2.2.2.2.1
  hβ := X.dom.2.2.2.2.2.2.1
  hββ := X.dom.2.2.2.2.2.2.2.1
  hβd := X.dom.2.2.2.2.2.2.2.2
  Br := Br
  hBr := hBr

/-- The cell of `π_{n+1}` of the first end of a bond of `𝖻^*(Λ)` lies in `Λ`: `Λ` is a union of cubes of `π_{n+1}`. -/
lemma kb_mem {b : LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)} (hb : b ∈ sBondSet 𝒢.S n 𝒢.bs) :
    WalkFamilies.kb (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) (𝒢.S.mM + 1) n b ∈ 𝒢.Λ := by
  obtain ⟨a, ha, he⟩ := hb
  rw [X.bs_eq] at ha
  obtain ⟨C, hC, hΛ⟩ := X.inner.cubes
  rw [← piSide_step 𝒢.S n] at hC hΛ
  have hz := ha.2.1
  rw [hΛ] at hz
  obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
  have h1 : (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef (cm b) = levelPoint 𝒢.S n a.2 :=
    (BlockFormDirichlet.LayerBump.ef_initialFine _ b).trans (congrArg (fun t => t.2.1) he).symm
  obtain ⟨h2, h3⟩ := kb_spec (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) (𝒢.S.mM + 1) n b
  have hmn : 𝒢.S.mM + 1 + n ≤ 𝒢.S.mT + 𝒢.S.k := by
    have := 𝒢.S.mM_le
    have := 𝒢.step.lt_k
    omega
  have h4 := cell_unique (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hmn h2 (hC hc) h3 (by rw [h1]; exact hzc)
  rw [h4, hΛ]
  refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
  refine (mem_cell (p := ellT 𝒢.S.L 𝒢.S.mT)).2 ?_
  rw [sub_self, norm_zero]
  exact div_nonneg (gridSide_pos 𝒢.S (𝒢.S.mM + 1) n).le zero_le_two

/-- **The family of `log(Γ_S/γ_r)` at the step**, with `κ₁ = (23/20)κ + 2` (see the module documentation). -/
def det (Br : ℝ) (hBr : 1 ≤ Br) : PairTerms.DetData (X.pset Br hBr) G where
  C := 𝔫.F.CL
  δ := 𝔫.F.δI / 8
  I := X.A.IL 𝒢.bs
  ω := X.A.ωL 𝒢.bs
  bn := (X.A.fam 𝒢.bs X.bs_sub).2.famL.choose
  K := X.A.KL 𝒢.bs
  hK := (X.A.fam 𝒢.bs X.bs_sub).2.famL.choose_spec
  hδ := div_pos 𝔫.F.δI_pos (by norm_num)
  hKl := (X.A.fam 𝒢.bs X.bs_sub).2.lieL
  hSE := seProper_stKL X.A.hD 𝔫.F.hme X.A.heM 𝔫.F.RW 𝔫.F.RX 𝔫.F.hRW 𝔫.F.hRXW X.hRX hG _ 𝒢.bs 𝔫.F.ccube 𝔫.F.cE 𝔫.F.cGam
    𝔫.F.cGam'U 𝔫.F.γbF 𝔫.F.γbU 𝔫.F.γr
  hloc := X.A.loc
  κ₁ := 23 / 20 * κ + 2
  hκ₁ := by
    have h : 0 ≤ κ := (by unfold kappaL; norm_num : (0 : ℝ) ≤ kappaL).trans X.hκ
    linarith only [h]
  hδM := by
    have h0 : (2 : ℝ) ≤ κ := (by unfold kappaL; norm_num : (2 : ℝ) ≤ kappaL).trans X.hκ
    have hL : (1 : ℝ) ≤ 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
    have h1 : 𝔫.F.δI * (𝒢.S.L : ℝ) ^ 𝒢.S.mM ≤ 𝔫.F.δI * (𝒢.S.L : ℝ) ^ (𝒢.S.mM + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (Nat.le_succ _)) 𝔫.F.δI_pos.le
    have h2 := X.block.1
    show 2 ^ 14 * (23 / 20 * κ + 2 + 1) ≤ 𝔫.F.δI / 8 * (𝒢.S.L : ℝ) ^ (𝒢.S.mM + 1)
    linarith only [h0, h1, h2]
  hsep := X.A.hsep
  Sset := Finset.univ.filter fun b => b ∈ sBondSet 𝒢.S n 𝒢.bs
  hSn := fun b hb => by
    obtain ⟨a, -, he⟩ := (Finset.mem_filter.1 hb).2
    exact (congrArg Prod.fst he).symm
  Λ := 𝒢.Λ
  hΛ := fun b hb => X.kb_mem (Finset.mem_filter.1 hb).2
  hΛO := X.inner.sub

/-- **The term `𝖤^d(Z; ·)`** of the determinant: the function of `lem:pair-terms` on `𝔓_Z`, extended to the pairs which a gauge
transformation with values in `G` maps into `𝔓_Z` by the value there, and by `0` to the others. -/
def Ed (Br : ℝ) (hBr : 1 ≤ Br) (Z : Set 𝒢.Tr) (q : PairOn (N := N) 𝒢.S Z) : ℂ :=
  if h : ∃ u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) ∧
      gaugePair 𝒢.S u q ∈ PairTerms.space hG (X.pset Br hBr) Z then
    PairTerms.EdPair hG (X.pset Br hBr) (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset Z (gaugePair 𝒢.S h.choose q) else 0

section EdInv

variable {Br : ℝ} {hBr : 1 ≤ Br} {Z : Set 𝒢.Tr}
  (hinv : ∀ q ∈ PairTerms.space hG (X.pset Br hBr) Z, ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
    (∀ x, w x ∈ G.carrier) → gaugePair 𝒢.S w q ∈ PairTerms.space hG (X.pset Br hBr) Z →
    PairTerms.EdPair hG (X.pset Br hBr) (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset Z (gaugePair 𝒢.S w q) =
      PairTerms.EdPair hG (X.pset Br hBr) (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset Z q)

include hinv

/-- The value of `𝖤^d(Z; ·)` at a pair with a transform in `𝔓_Z`. -/
lemma Ed_eq {q : PairOn (N := N) 𝒢.S Z} {u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier) (hq : gaugePair 𝒢.S u q ∈ PairTerms.space hG (X.pset Br hBr) Z) :
    X.Ed Br hBr Z q = PairTerms.EdPair hG (X.pset Br hBr) (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset Z
      (gaugePair 𝒢.S u q) := by
  have h : ∃ u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) ∧
      gaugePair 𝒢.S u q ∈ PairTerms.space hG (X.pset Br hBr) Z := ⟨u, hu, hq⟩
  rw [Ed, dite_eq_left h]
  have e : gaugePair 𝒢.S (fun x => h.choose x * (u x)⁻¹) (gaugePair 𝒢.S u q) = gaugePair 𝒢.S h.choose q := by
    rw [gaugePair_gaugePair]
    exact congrArg (fun v => gaugePair 𝒢.S v q) (funext fun x => inv_mul_cancel_right _ _)
  rw [← e]
  exact hinv _ hq _ (fun x => G.carrier.mul_mem (h.choose_spec.1 x) (G.carrier.inv_mem (hu x))) (by rw [e]; exact h.choose_spec.2)

/-- On `𝔓_Z` it is the function of `lem:pair-terms`. -/
lemma Ed_space {q : PairOn (N := N) 𝒢.S Z} (hq : q ∈ PairTerms.space hG (X.pset Br hBr) Z) :
    X.Ed Br hBr Z q = PairTerms.EdPair hG (X.pset Br hBr) (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset Z q := by
  have h := X.Ed_eq hinv (u := fun _ => 1) (fun _ => G.carrier.one_mem) (q := q) (by rwa [gaugePair_one])
  rwa [gaugePair_one] at h

/-- **`𝖤^d(Z; ·)` is invariant under the gauge transformations with values in `G`.** -/
lemma Ed_gauge (q : PairOn (N := N) 𝒢.S Z) {w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) : X.Ed Br hBr Z (gaugePair 𝒢.S w q) = X.Ed Br hBr Z q := by
  by_cases h : ∃ u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) ∧
      gaugePair 𝒢.S u q ∈ PairTerms.space hG (X.pset Br hBr) Z
  · obtain ⟨u, hu, hq⟩ := h
    have e : gaugePair 𝒢.S (fun x => u x * (w x)⁻¹) (gaugePair 𝒢.S w q) = gaugePair 𝒢.S u q := by
      rw [gaugePair_gaugePair]
      exact congrArg (fun v => gaugePair 𝒢.S v q) (funext fun x => inv_mul_cancel_right _ _)
    rw [X.Ed_eq hinv (fun x => G.carrier.mul_mem (hu x) (G.carrier.inv_mem (hw x))) (by rw [e]; exact hq), e, X.Ed_eq hinv hu hq]
  · have h' : ¬ ∃ u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) ∧
        gaugePair 𝒢.S u (gaugePair 𝒢.S w q) ∈ PairTerms.space hG (X.pset Br hBr) Z := fun ⟨u, hu, hq⟩ =>
      h ⟨fun x => u x * w x, fun x => G.carrier.mul_mem (hu x) (hw x), by rwa [gaugePair_gaugePair] at hq⟩
    rw [Ed, Ed, dite_eq_right h, dite_eq_right h']

end EdInv

/-- **The term `𝖹(Z; ·)`** of the Jacobian of the averages. -/
def Zd (Br : ℝ) (hBr : 1 ≤ Br) (Z : Set 𝒢.Tr) (q : PairOn (N := N) 𝒢.S Z) : ℂ := PairTerms.ZPair hG (X.pset Br hBr) Z q

/-- **The space of the theorem lies in the space of `lem:pair-terms`.** -/
theorem space_sub {Br : ℝ} (hBr : 1 ≤ Br) {a₀ a₁ : ℝ} (hR : X.SpaceRadii Br a₀ a₁) {r : ℝ} (hr : G.IsLogRadius r)
    (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3) (Z : Set 𝒢.Tr) :
    pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ ⊆ PairTerms.space hG (X.pset Br hBr) Z := by
  rintro q ⟨U, A', h⟩
  obtain ⟨K, ψ, p, hs⟩ := hR.exists_stepRep hBr hr hγ h
  have hsum : 7 * (Br * a₀ + a₁) < 8 * gamF 𝔫.CA 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp := by
    have h1 := hR.sum
    have h2 : 0 < Br * a₀ + a₁ := add_pos (mul_pos (zero_lt_one.trans_le hBr) hR.pos₀) hR.pos₁
    linarith only [h1, h2]
  obtain ⟨⟨h3, h4⟩, -⟩ := gamF_room X.one_le_M X.CA_nonneg hBr hR.pos₀ hR.pos₁ hsum le_rfl
    (mul_nonneg X.CA_nonneg (by have := X.one_le_M; positivity))
  rw [add_zero, mul_one] at h3 h4
  have hd := hs.div
  rw [𝒢.numbers.βd_eq] at hd
  exact ⟨{ α₀ := a₀, α₁ := a₁, γ₀ := a₀, pos₀ := hR.pos₀, pos₁ := hR.pos₁, pos₂ := hR.pos₀, adm := h3, admγ := h4
           r := { U := U, A' := A', K := K, ψ := ψ, p := p, second_mem := h.second_mem, rep := h.rep, real_mem := h.real_mem
                  real_plaq := h.real_plaq, boxes := hs.boxes, form_mem := h.form_mem, form_sup := h.form_sup
                  form_grad := h.form_grad, plaq_bound := h.plaq_bound, div := hd, skew := hs.skew } }⟩

end FluctStep

/-- **`lem:pair-terms`(ii) at the step** (see the module documentation): there is a threshold `c₀` for the number `c_Γ`,
which depends on `G` and `L`, such that both terms have the properties on the space of the theorem. -/
theorem det_terms {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ r : ℝ, G.IsLogRadius r ∧ ∀ {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
      {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ Real.log (1 + r) / 3 → ∀ {Br : ℝ} (hBr : 1 ≤ Br) {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ Z : Set 𝒢.Tr, Z ⊆ 𝒢.Λ → IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty →
      -- holomorphy
      (HolomorphicOnPairs 𝒢.S G (X.Ed Br hBr Z) (pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁) ∧
        HolomorphicOnPairs 𝒢.S G (X.Zd Br hBr Z) (pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁)) ∧
      -- gauge invariance
      (∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁, ∀ w : Site (SequenceAverages.N0 𝒢.S) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        X.Ed Br hBr Z (gaugePair 𝒢.S w q) = X.Ed Br hBr Z q ∧ X.Zd Br hBr Z (gaugePair 𝒢.S w q) = X.Zd Br hBr Z q) ∧
      -- on the space, the first is the function of `lem:pair-terms`
      (∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁, X.Ed Br hBr Z q =
        PairTerms.EdPair hG (X.pset Br hBr) (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset Z q) ∧
      -- bounds
      (∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁,
        ‖X.Ed Br hBr Z q‖ ≤ (X.det Br hBr).Cdet hG * Real.exp (-(23 / 20 * κ * linearSize 𝒢.S (n + 1) Z)) ∧
        ‖X.Zd Br hBr Z q‖ ≤ 22 * (Module.finrank ℝ (JacReal.VR hG) : ℝ) * ((𝒢.S.L ^ 𝒢.S.mM : ℕ) + 1 : ℝ) ^ 4) ∧
      ∀ q : PairOn (N := N) 𝒢.S Z, 15 < linearSize 𝒢.S (n + 1) Z → X.Zd Br hBr Z q = 0 := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius G
  obtain ⟨c₁, hc₁, H₁⟩ := (PairTerms.pair_terms hG hGc hconn hN R₀.L hR₀).2
  obtain ⟨c₂, hc₂, H₂⟩ := PairTerms.pair_terms_holo (hG := hG) hGc hconn hN R₀.L hR₀
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, r, hr, ?_⟩
  intro P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X hc hγ Br hBr a₀ a₁ hR Z hZ hZd hZne
  have hsub := X.space_sub hBr hR hr hγ Z
  have hR3 : 3 ≤ 𝒢.S.R := (by norm_num : 3 ≤ 27).trans 𝒢.step.sep
  obtain ⟨-, h1⟩ := H₁ (X.pset Br hBr) 𝒢.L_eq (hc.trans (min_le_left _ _)) hR3 (X.det Br hBr)
  obtain ⟨-, -, hinv, hinvZ, -, hbd, hzero⟩ := h1 Z hZ hZd hZne
  obtain ⟨hE, hZh⟩ := H₂ (X.pset Br hBr) 𝒢.L_eq (hc.trans (min_le_right _ _)) hR3 (X.det Br hBr) Z hZ hZd hZne
  refine ⟨⟨(hE _ fun q hq => X.Ed_space hinv hq).mono hsub, hZh.mono hsub⟩, fun q hq w hw => ⟨X.Ed_gauge hinv q hw,
    hinvZ q (hsub hq) w hw⟩, fun q hq => X.Ed_space hinv (hsub hq), fun q hq => ⟨?_, (hbd q (hsub hq)).2⟩, hzero⟩
  rw [X.Ed_space hinv (hsub hq)]
  refine (hbd q (hsub hq)).1.trans_eq ?_
  have e : -((X.det Br hBr).κ₁ - 2) * linearSize (X.pset Br hBr).S ((X.pset Br hBr).n + 1) Z =
      -(23 / 20 * κ * linearSize 𝒢.S (n + 1) Z) := by
    show -(23 / 20 * κ + 2 - 2) * linearSize 𝒢.S (n + 1) Z = _
    ring
  rw [e]

end WalkFamilies

end CoreLean
