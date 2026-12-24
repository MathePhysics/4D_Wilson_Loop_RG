module

public import CoreLean.BlockHolonomies
public import CoreLean.PairTerms4

@[expose] public section

/-! # `lem:pair-terms`(i): the number `𝗓_c` of a bond as a function of the pair

BALABAN_CORE.tex, `lem:pair-terms`(i): "If `X_c ⊂ Λ` and `(𝐔, 𝐉) ∈ 𝔓_{X_c}`, then the average `Mⁿ(𝐔)` on
`(Δ'_c)^{(n)}_b` […] satisfies the hypotheses of `lem:jacobian-factor` at `c`, and the number
`𝗓_c(𝐔) := 𝗓_c(Mⁿ(𝐔))` of that lemma satisfies `|𝗓_c(𝐔)| ≤ d/3`; at a fixed real part `U` it is a holomorphic function
of the form `A'` of `𝐔 = e^{ia₀A'}U`, and it is invariant under the gauge transformations of the sites of `X_c` with
values in `G`." The proof: "`𝗓_c(Mⁿ(𝐔))` does not depend on the decomposition `e^{iX}V`; it is at most `d/3` by (ii),
and holomorphic in `X`, hence in `A'`, by (iii). A gauge transformation `w` of the sites of `X_c` with values in `G`
transforms `Mⁿ(𝐔)` on the bonds of `Δ'_c` by its values at the sites of `T^{(n)}` (`lem:average`(iii)), and part (v)
of that lemma gives the invariance."

* `zc`: `𝗓_c(𝐕) = 𝗓_c(Mⁿ(𝐕))`, the number of `lem:jacobian-factor` (`JacF.zJ`) at the average of the configuration, at
  the first end `c₋` of the bond in the units of `T^{(n)}`.
* `zc_frame`: under the smallness `c_Γ ≤ c₀` (`c₀` the number of `moved_frame_small` for `L` and a given bound `ε`), at a
  pair of `𝔓_Z` with `Z` as in `cube_at_bond`, for every holomorphic family `P(p)` of configurations through the
  configuration of the pair, `Mⁿ(P(p)) = e^{iX(p)}W` on the bonds of `B¹(c)` near `p₀`, with the hypotheses of
  `lem:jacobian-factor` at `p₀` and `α' + ξ ≤ ε`.
* `zc_props`: with `ε = c_um` (`jacobian_factor`): `|𝗓_c(𝐔)| ≤ d/3` (part (ii) of `lem:jacobian-factor` at `e^{iX}W`,
  `zJ_congr`); `A'' ↦ 𝗓_c(e^{ia₀A''}U)` is holomorphic at `A'` (`P(A'') = e^{ia₀A''}U`, part (iii) at `W` composed with
  `X`); and `𝗓_c` takes the same value at the gauge transform `(𝐔^w, Ad_w𝐉)` of the pair, for `w` with values in `G`:
  the configuration of the transformed pair is `𝐔^w` on the bonds of `Z` (`pairConfig_gaugePair`), the blocks of the
  sites of `Δ'_c` lie in `Z` (`box_sub_enl9`), so that `Mⁿ` of the transformed pair is `Mⁿ(𝐔^w) = Mⁿ(𝐔)^{w'}`,
  `w' = w ∘ ups_n`, on the bonds of `B¹(c)` (`Vq_local_blocks`, `Vq_gauge`), which is `(e^{iX}W)^{w'} =
  e^{iAd_{w'}X}W^{w'}` there (`moveC_gauge`); `W^{w'}` is a gauge field with the same moduli of the plaquettes
  (`plaq_gauge`, `hs_conj_sub_one`), `Ad_{w'}X` has values in `𝔤^c` and the same norms (`Ad_mem_lieC`, `opNorm_Ad`), and
  part (v) of `lem:jacobian-factor` gives the invariance. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity RetainedUnit
  RetainedSmallField PairConcrete WalkFamilies MultiscaleAverages RetainedGauge BlockFormDirichlet
  RetainedVariational LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`𝗓_c(𝐕) := 𝗓_c(Mⁿ(𝐕))`**: the number of `lem:jacobian-factor` at the average of the configuration, at the bond
`c` of `T^{(n+1)}` (first end `c₋ = up(c.2)` in the units of `T^{(n)}`, direction `c.1`). -/
def zc (P : Setting) (c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)))
    (V : Config N (SequenceAverages.N0 P.S)) : ℂ :=
  JacF.zJ hG (Vq (hS P.S) P.S.mT P.S.k V P.n) (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) c.1 (hS P.S)

omit [NeZero N] in
/-- The extension by `0` of a `1`-form on the bonds of `Z`, as a continuous linear map. -/
def formValueL (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) :
    (XBonds S Z → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.toContinuousLinearMap
    { toFun := formValue S Z
      map_add' := fun A B => by
        funext μ x
        simp only [formValue, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a A => by
        funext μ x
        simp only [formValue, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

omit [NeZero N] in
@[simp] lemma formValueL_apply (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) (A : XBonds S Z → Mat) :
    formValueL S Z A = formValue S Z A := rfl

variable {hG}

/-- **The frame of `Mⁿ` along a holomorphic family through the configuration of a pair** (see the module
documentation). -/
theorem zc_frame (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L₀ : ℕ) (hL₀ : 28 ≤ L₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (P : Setting), P.S.L = L₀ → P.cGam ≤ c₀ → 3 ≤ P.S.R →
    ∀ {Z : Set (Tor (ellT P.S.L P.S.mT))}, Z ⊆ P.S.Ω (P.n + 1) →
      IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) Z →
    ∀ (c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1))) (_ : c ∈ cO P.S P.n),
      (∀ z, dist z (levelPoint P.S (P.n + 1) c.2) ≤ gridSide P.S (P.S.L ^ P.S.mM) P.n → z ∈ Z) →
    ∀ (q : PairOn (N := N) P.S Z) (_ : RepC hG P q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Pf : E → Config N (SequenceAverages.N0 P.S)) (p₀ : E),
      (∀ μ z, AnalyticAt ℂ (fun p => ((Pf p μ z : GLN) : Mat)) p₀) → Pf p₀ = pairConfig P.S q →
    ∃ (W : Config N (nn (hS P.S) P.S.mT P.S.k P.n)) (X : E → Form1 N (nn (hS P.S) P.S.mT P.S.k P.n)) (α ξ : ℝ),
      LatticeKappa.IsGField G W ∧ 0 ≤ α ∧ 0 ≤ ξ ∧ α + ξ ≤ ε ∧
      (∀ μ' ν' z, z ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        z + unit _ μ' ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        z + unit _ ν' ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        z + unit _ μ' + unit _ ν' ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        hs (((plaq W μ' ν' z : GLN) : Mat) - 1) ≤ α) ∧
      (∀ ν z, z ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        z + unit _ ν ∈ DeltaP (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) →
        X p₀ ν z ∈ G.lieC ∧ ‖X p₀ ν z‖ ≤ ξ) ∧
      AnalyticAt ℂ X p₀ ∧
      (∀ᶠ p in 𝓝 p₀, ∀ ν z, BondBc (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) (hS P.S) c.1 ν z →
        Vq (hS P.S) P.S.mT P.S.k (Pf p) P.n ν z = AverageHolo.moveC W (X p) ν z) := by
  have hh : 1 ≤ (L₀ - 1) / 2 := by omega
  obtain ⟨c₁, hc₁, hF⟩ := moved_frame_small G hGc hN ((L₀ - 1) / 2) hh hε
  refine ⟨c₁, hc₁, fun P hPL hcG hR3 Z hZΩ hZc c hc hball q C E _ _ Pf p₀ hPf hPf₀ => ?_⟩
  obtain ⟨q₀, hq, hqn, hx, hsub⟩ := cube_at_bond hR3 c hc hball
  have hadm := C.admissible hZΩ hZc
  have hQ : C.r.q1 ∈ P.Q G q₀ 0 := hadm q₀ 0 hq (Nat.zero_le _) (by simpa using hsub)
  obtain ⟨α, α₁, hα, hα₁, hlt, U0, B, hUB, hSW⟩ := qsmall_of_Q hQ
  rw [hqn] at hSW
  have hbox := box_sub_enl9 c hc hqn hx
  have hhS : hS P.T = (L₀ - 1) / 2 := by
    show (P.S.L - 1) / 2 = (L₀ - 1) / 2
    rw [hPL]
  exact hF P.T hhS P.hlev P.hn.le hα hα₁ (hlt.trans_le hcG) hSW Pf p₀ hPf
    (fun μ x h1 h2 => by rw [hPf₀]; exact hUB μ x h1 h2) (RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c) c.1 hbox

/-- **`lem:pair-terms`(i), the properties of `𝗓_c`** (see the module documentation): there is `c₀ > 0` (depending on `L`
and `G`) such that, when `c_Γ ≤ c₀`, at a pair of `𝔓_Z` with `Z` a union of cubes of `π_{n+1}` in `Ω_{n+1}` which
contains the closed ball of the radius `Ma_n` about the first end of a bond `c ∈ 𝖼(𝒪)`: `|𝗓_c(𝐔)| ≤ d/3`; at the real
part `U` of a representative, `A'' ↦ 𝗓_c(e^{ia₀A''}U)` is holomorphic at its form `A'`; and `𝗓_c` takes the same value
at the gauge transform of the pair by a gauge transformation with values in `G`. -/
theorem zc_props (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (hN : 1 ≤ N) (L₀ : ℕ)
    (hL₀ : 29 ≤ L₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (P : Setting), P.S.L = L₀ → P.cGam ≤ c₀ → 3 ≤ P.S.R →
    ∀ {Z : Set (Tor (ellT P.S.L P.S.mT))}, Z ⊆ P.S.Ω (P.n + 1) →
      IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) Z →
    ∀ (c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1))), c ∈ cO P.S P.n →
      (∀ z, dist z (levelPoint P.S (P.n + 1) c.2) ≤ gridSide P.S (P.S.L ^ P.S.mM) P.n → z ∈ Z) →
    ∀ (q : PairOn (N := N) P.S Z) (C : RepC hG P q),
      ‖zc hG P c (pairConfig P.S q)‖ ≤ (Module.finrank ℝ (JacReal.VR hG) : ℝ) / 3 ∧
      AnalyticAt ℂ (fun A'' : XBonds P.S Z → Mat => zc hG P c
        (AverageHolo.moveC (supportedConfigValue P.S (fineSet P.S Z) C.r.U) (aC P.S • formValue P.S Z A''))) C.r.A' ∧
      ∀ w : Site (SequenceAverages.N0 P.S) → GLN, (∀ x, w x ∈ G.carrier) →
        zc hG P c (pairConfig P.S (gaugePair P.S w q)) = zc hG P c (pairConfig P.S q) := by
  have hh28 : 28 ≤ 2 * ((L₀ - 1) / 2) + 1 := by omega
  obtain ⟨cum, hcum, hJ⟩ := JacStmt.jacobian_factor hG hGc hconn ((L₀ - 1) / 2) 1 hh28 one_pos
  obtain ⟨c₀, hc₀, hF⟩ := zc_frame (G := G) (hG := hG) hGc hN L₀ (by omega) hcum
  refine ⟨c₀, hc₀, fun P hPL hcG hR3 Z hZΩ hZc c hc hball q C => ?_⟩
  have hhS : hS P.S = (L₀ - 1) / 2 := by unfold hS; rw [hPL]
  rw [← hhS] at hJ
  -- the room on the lattice of the order `n`
  have hroom8 : 8 * hS P.S + 8 ≤ nn (hS P.S) P.S.mT P.S.k P.n := by
    unfold nn
    rw [← L_eq]
    have h2 : P.S.L ^ 2 ≤ P.S.L ^ (P.S.mT + (P.S.k - P.n)) :=
      Nat.pow_le_pow_right P.S.Lpos (by have := P.two_le_mT; omega)
    have hLe := L_eq P.S
    have hL := P.hL
    have hsq : 28 * P.S.L ≤ P.S.L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hL
    generalize P.S.L ^ (P.S.mT + (P.S.k - P.n)) = A at h2 ⊢
    generalize P.S.L ^ 2 = B at h2 hsq
    omega
  have hroom : 4 * hS P.S + 2 ≤ nn (hS P.S) P.S.mT P.S.k P.n := by omega
  set y := RetainedUnit.cm (hS P.S) P.S.mT P.S.k P.n c
  -- (ii): the bound, at the constant family
  obtain ⟨W, X, α, ξ, hW, hα, hξ, hαξ, hpl, hX0, -, hev⟩ := hF P hPL hcG hR3 hZΩ hZc c hc hball q C
    (fun _ : ℂ => pairConfig P.S q) 0 (fun _ _ => analyticAt_const) rfl
  have heq := hev.self_of_nhds
  obtain ⟨-, -, hb, -, -, -, hv⟩ := hJ (nn (hS P.S) P.S.mT P.S.k P.n) hroom8 y c.1 W (X 0) α ξ hW hpl hX0 hα hξ hαξ
  have hz0 : zc hG P c (pairConfig P.S q) = JacF.zJ hG (AverageHolo.moveC W (X 0)) y c.1 (hS P.S) :=
    zJ_congr hG hroom heq
  refine ⟨hz0 ▸ hb, ?_, fun w hw => ?_⟩
  · -- (iii): along `A'' ↦ e^{ia₀A''}U`
    set Pf : (XBonds P.S Z → Mat) → Config N (SequenceAverages.N0 P.S) := fun A'' =>
      AverageHolo.moveC (supportedConfigValue P.S (fineSet P.S Z) C.r.U) (aC P.S • formValue P.S Z A'')
    have hPf : ∀ μ z, AnalyticAt ℂ (fun p => ((Pf p μ z : GLN) : Mat)) C.r.A' := fun μ z =>
      (RelativeAverage.moveC_analyticAt _ _ μ z).comp ((aC P.S • formValueL P.S Z).analyticAt _)
    have hPf₀ : Pf C.r.A' = pairConfig P.S q := (pairConfig_eq_moveC q C.r.U C.r.A' C.r.rep).symm
    obtain ⟨W', X', α', ξ', hW', hα', hξ', hαξ', hpl', hX0', hXan, hev'⟩ :=
      hF P hPL hcG hR3 hZΩ hZc c hc hball q C Pf C.r.A' hPf hPf₀
    obtain ⟨-, -, -, -, han, -, -⟩ :=
      hJ (nn (hS P.S) P.S.mT P.S.k P.n) hroom8 y c.1 W' (X' C.r.A') α' ξ' hW' hpl' hX0' hα' hξ' hαξ'
    refine (han.comp hXan).congr ?_
    filter_upwards [hev'] with p hp
    exact (zJ_congr hG hroom hp).symm
  · -- the invariance
    obtain ⟨q₀, -, hqn, hx, hsub⟩ := cube_at_bond hR3 c hc hball
    have hbox := box_sub_enl9 c hc hqn hx
    have hZ : ∀ z ∈ DeltaP y (hS P.S), blockN P.S P.n z ⊆ fineSet P.S Z := fun z hz x hxz =>
      (hsub (hbox (Set.mem_biUnion hz hxz))).1
    set w' : Site (nn (hS P.S) P.S.mT P.S.k P.n) → GLN := w ∘ SFCov.ups (hS P.S) P.S.mT P.S.k P.n
    -- `Mⁿ` of the transformed pair is `Mⁿ(𝐔)^{w'}` on the bonds of `B¹(c)`
    have h1 : ∀ ν z, BondBc y (hS P.S) c.1 ν z →
        Vq (hS P.S) P.S.mT P.S.k (pairConfig P.S (gaugePair P.S w q)) P.n ν z =
          (Vq (hS P.S) P.S.mT P.S.k (pairConfig P.S q) P.n).gauge w' ν z := by
      intro ν z hνz
      have hz1 := inBc_deltaP hνz.1
      have hz2 := inBc_deltaP hνz.2
      rw [← Vq_gauge (hS P.S) P.S.mT P.S.k (pairConfig P.S q) w P.hn.le]
      refine Vq_local_blocks P.S P.hn.le P.hlev (Q := fineSet P.S Z) (fun κ x hx hx' => ?_) (hZ z hz1) (hZ _ hz2)
      exact pairConfig_gaugePair P.S q w (c := (κ, x)) ⟨hx, hx'⟩
    -- `(e^{iX}W)^{w'} = e^{iAd_{w'}X}W^{w'}` on the bonds of `B¹(c)`
    have h2 : ∀ ν z, BondBc y (hS P.S) c.1 ν z →
        (Vq (hS P.S) P.S.mT P.S.k (pairConfig P.S q) P.n).gauge w' ν z =
          AverageHolo.moveC (W.gauge w') (RelativeAverage.AdF w' (X 0)) ν z := by
      intro ν z hνz
      rw [RelativeAverage.moveC_gauge]
      simp only [Config.gauge]
      rw [heq ν z hνz]
    have hwG : ∀ z, w' z ∈ G.carrier := fun z => hw _
    have hwU : ∀ z, ((w' z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => G.unitary _ (hwG z)
    have hWg : LatticeKappa.IsGField G (W.gauge w') := fun μ z =>
      G.carrier.mul_mem (G.carrier.mul_mem (hwG z) (hW μ z)) (G.carrier.inv_mem (hwG _))
    have hpl' : ∀ μ' ν' z, z ∈ DeltaP y (hS P.S) → z + unit _ μ' ∈ DeltaP y (hS P.S) →
        z + unit _ ν' ∈ DeltaP y (hS P.S) → z + unit _ μ' + unit _ ν' ∈ DeltaP y (hS P.S) →
        hs (((plaq (W.gauge w') μ' ν' z : GLN) : Mat) - 1) ≤ α := by
      intro μ' ν' z h1 h2 h3 h4
      rw [plaq_gauge]
      have hinv : ((((w' z)⁻¹ : GLN) : Mat)) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        rw [LatticePaths.inv_val_eq_star (hwU z)]; exact Unitary.star_mem (hwU z)
      have e : w' z * plaq W μ' ν' z * (w' z)⁻¹ = ((w' z)⁻¹)⁻¹ * plaq W μ' ν' z * (w' z)⁻¹ := by rw [inv_inv]
      rw [e, BlockHolonomies.hs_conj_sub_one hinv]
      exact hpl μ' ν' z h1 h2 h3 h4
    have hX' : ∀ ν z, z ∈ DeltaP y (hS P.S) → z + unit _ ν ∈ DeltaP y (hS P.S) →
        RelativeAverage.AdF w' (X 0) ν z ∈ G.lieC ∧ ‖RelativeAverage.AdF w' (X 0) ν z‖ ≤ ξ := by
      intro ν z h1 h2
      obtain ⟨hm, hn'⟩ := hX0 ν z h1 h2
      refine ⟨GaugeGroup.Ad_mem_lieC hG (AverageHolo.carrier_le_complexified G hGc hconn (hwG z)) hm, ?_⟩
      show ‖Ad (w' z) (X 0 ν z)‖ ≤ ξ
      rw [GaugeGroup.opNorm_Ad (hwG z)]
      exact hn'
    have hinv := hv w' (W.gauge w') (RelativeAverage.AdF w' (X 0)) α ξ hWg hpl' hX' hα hξ hαξ
      (fun ν z _ _ => by rw [RelativeAverage.moveC_gauge]) (fun z _ => hwG z)
    calc zc hG P c (pairConfig P.S (gaugePair P.S w q))
        = JacF.zJ hG ((Vq (hS P.S) P.S.mT P.S.k (pairConfig P.S q) P.n).gauge w') y c.1 (hS P.S) :=
          zJ_congr hG hroom h1
      _ = JacF.zJ hG (AverageHolo.moveC (W.gauge w') (RelativeAverage.AdF w' (X 0))) y c.1 (hS P.S) :=
          zJ_congr hG hroom h2
      _ = JacF.zJ hG (AverageHolo.moveC W (X 0)) y c.1 (hS P.S) := hinv
      _ = zc hG P c (pairConfig P.S q) := hz0.symm

end PairTerms
end CoreLean
