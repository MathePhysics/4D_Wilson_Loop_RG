module

public import CoreLean.PresLieBase
public import CoreLean.DetGauge
public import CoreLean.PairTerms6
public import CoreLean.PairTerms5
public import CoreLean.LADomGauge
public import CoreLean.LAGaugeJ

@[expose] public section

/-! # `lem:pair-terms`(ii): the functions `𝖤^d(X; ·)` and `𝖹(X; ·)`, their bounds and their invariance

BALABAN_CORE.tex, `lem:pair-terms`(ii): "Let `𝖹(X; (𝐔, 𝐉)) := Σ_{c : X_c = X} 𝗓_c(𝐔)` (`eq:jacobian-polymer`), the sum
over the positive bonds `c` of `T^{(n+1)}`. The functions `𝖤^d(X; ·)` and `𝖹(X; ·)` are invariant under the gauge
transformations of the sites of `X` with values in `G`, […] and `|𝖤^d(X; ·)| ≤ C_det e^{-(κ₁-2)d_{n+1}(X)}`,
`|𝖹(X; ·)| ≤ 22d(M + 1)⁴` (`eq:pair-terms-bounds`), with `𝖹(X; ·) = 0` unless `d_{n+1}(X) ≤ 15`."

* `DetData`: the setting of `lem:determinant-polymers` for the step: a family `(K_ι)` of operators of data on the local
  domains `𝔔_{ΓX}` with the constants `(C, 0, δ)` (in the core the family of `lem:logarithm-walks`), with the property
  (i) of `lem:second-entry` (`SEProper` for `VOk`), the number `κ₁ ≥ 2` with `2¹⁴(κ₁ + 1) ≤ δM L`, the set `S` of bonds
  of the layer `n` whose cubes `k_b` lie in the region `Λ ⊂ Ω_{n+1}` (`𝒪 = Ω_{n+1}`), and the remaining hypotheses of
  `determinant_polymers` (`hsep`, the locality `IsLocalDomains`). `Cdet` is the number `C_det` of the lemma.
* `EdPair_bound`: at a pair of `𝔓_X`, `X ⊂ Λ` a polymer, `|𝖤^d(X; q)| ≤ C_det#(X)e^{-(κ₁-1)#(X)}` at the quadruple
  `q₁` (`norm_Ed_leW`, admissible on `X⁻`), `#(X)e^{-#(X)} ≤ 1`, and `d_{n+1}(X) ≤ #(X)` (`linearSize_le_card`).
* `EdPair_gauge`: `𝖤^d(X; ·)` takes the same value at a pair and at its gauge transform by a gauge transformation with
  values in `G`, when both lie in `𝔓_X`: at the quadruple of `q` and at its transform, which is admissible on `X⁻`
  (`admissible_QGamXT_gauge`), `𝖤^d(X)` agrees (`Ed_gaugeW`, `lem:determinant-polymers`(ii)); the transform of the
  quadruple of `q` has the configuration of the transformed pair on the bonds of `X` (`pairConfig_gaugePair`) and its
  second entry at the interior bonds (`quad_J_gauge`, `q1_J`), so that it gives the value at the quadruple of the
  transformed pair (`Ed_congr_local`).
* `ZPair`: `𝖹(X; ·)`; `ZPair_eq_zero` (`𝖹(X; ·) = 0` unless `d_{n+1}(X) ≤ 15`, `X = X_c`, `Xc_linearSize`);
  `card_bonds_le` (at most `64M⁴` bonds `c` with `X_c = X`: their first ends lie in `X = X_c`, of at most `16` cubes, each
  containing at most `M⁴` points of `T^{(n+1)}`, `card_sites_cells`); `zpair_props` (the bound `22d(M + 1)⁴`, the
  holomorphy in the form `A'` at a fixed real part, and the invariance, term by term from `zc_props`). -/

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

/-- **The setting of `lem:determinant-polymers` for the step** (see the module documentation). -/
structure DetData (P : Setting) (G : GaugeGroup N) : Type 1 where
  C : ℝ
  δ : ℝ
  I : Type
  ω : I → RWalk P.hD P.RW
  bn : I → ℝ
  K : I → Quad P.T N → (LBond P.T → Mat) →L[ℂ] (LBond P.T → Mat)
  hK : IsWalkFamily G (dataKind P.T) (dataKind P.T) (P.Q G) C 0 δ ω bn K
  hδ : 0 < δ
  hKl : ∀ ι Φ, PresLie G (K ι Φ)
  hSE : GridMaps.SEProper (P.Q G) (WalkFamilies.VOk G) ω K
  hloc : IsLocalDomains G (P.Q G)
  κ₁ : ℝ
  hκ₁ : 2 ≤ κ₁
  hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (P.T.L : ℝ) ^ P.m
  hsep : 27 * ((20 + 2 * P.RW) * P.T.L) ≤ P.T.R
  Sset : Finset (LBond P.T)
  hSn : ∀ b ∈ Sset, b.1.1 = P.n
  Λ : Set (Tor (ellT P.S.L P.S.mT))
  hΛ : ∀ b ∈ Sset, kb P.m P.n b ∈ Λ
  hΛO : Λ ⊆ P.S.Ω (P.n + 1)

namespace DetData

variable {P : Setting} (D : DetData P G)

/-- **`C_det = 2(LM + 1)⁴ dim 𝔤 e^{17(κ₁ + 1)} N_𝒟 C`**, the number of `lem:determinant-polymers`. -/
def Cdet : ℝ :=
  2 * (((P.T.L ^ P.m : ℕ) : ℝ) + 1) ^ 4 * (Module.finrank ℝ (JacReal.VR hG) : ℝ) * Real.exp (17 * (D.κ₁ + 1)) *
    countND P.RW * D.C

end DetData

namespace Setting

variable (P : Setting)

lemma h4L : 4 < P.T.L := by have := P.hL; show 4 < P.S.L; omega

lemma hMwm : (20 + 2 * P.RW) * P.T.L * P.T.L ^ P.T.mM ≤ P.T.L ^ P.m := by
  show (20 + 2 * P.RW) * P.S.L * P.S.L ^ P.mw ≤ P.S.L ^ (P.S.mM + 1)
  exact P.hMw.trans (Nat.pow_le_pow_right P.S.Lpos (by omega))

lemma hΩT : P.T.Ω (P.n + 1) = ∅ := by
  show (walkSeq P.S P.n P.mw P.hmw P.hC).Ω _ = _
  rw [walkSeq_Ω, oldSeq_Ω_gt P.S (Nat.lt_succ_self _)]
  rfl

lemma hRM : P.T.L ≤ P.T.R * P.T.L ^ P.T.mM := by
  show P.S.L ≤ P.S.R * P.S.L ^ (P.S.mM - P.mw) * P.S.L ^ P.mw
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (show P.mw ≤ P.S.mM from P.hmw)]
  have h1 : P.S.L ≤ P.S.L ^ P.S.mM := Nat.le_self_pow (by
    intro h0; have h := P.twentyL_le_M; rw [h0, pow_zero] at h; have := P.S.Lpos; omega) _
  have h2 := P.S.one_le_R
  calc P.S.L ≤ P.S.L ^ P.S.mM := h1
    _ = 1 * P.S.L ^ P.S.mM := (one_mul _).symm
    _ ≤ P.S.R * P.S.L ^ P.S.mM := Nat.mul_le_mul_right _ h2

end Setting

variable {hG}

/-- **`lem:pair-terms`(ii), the bound of `𝖤^d(X; ·)`**: at a pair of `𝔓_X`, `X ⊂ Λ` a polymer of `π_{n+1}`,
`|𝖤^d(X; q)| ≤ C_det e^{-(κ₁-2)d_{n+1}(X)}`. -/
theorem EdPair_bound (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {P : Setting}
    (D : DetData P G) {X : Set (Tor (ellT P.S.L P.S.mT))} (hXΛ : X ⊆ D.Λ) (hXd : IsLocDomain P.S (P.n + 1) X)
    (hne : X.Nonempty) {q : PairOn (N := N) P.S X} (hq : q ∈ space hG P X) :
    ‖EdPair hG P D.ω D.K D.Sset X q‖ ≤ D.Cdet hG * Real.exp (-(D.κ₁ - 2) * linearSize P.S (P.n + 1) X) := by
  obtain ⟨C⟩ := hq
  have hZc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) X := hXd.isCubeUnion
  have hZΩ : X ⊆ P.S.Ω (P.n + 1) := hXΛ.trans D.hΛO
  rw [EdPair_eq hGc hconn D.hSE D.Sset hZΩ hZc C]
  have hκ : 1 ≤ D.κ₁ := by have := D.hκ₁; linarith
  have hlat : ∀ c ∈ P.cen X, c ∈ Lat (ellT P.T.L P.T.mT) (piSide (S := P.T) P.m P.n) := fun c hc =>
    (P.mem_cen.1 hc).1
  have h1 := norm_Ed_leW hG P.hmn P.h4L P.hMwm P.hΩT D.hsep P.hRM D.hK D.hδ (fun ι Φ => D.hKl ι Φ) hκ D.hδM D.Sset
    D.hSn hlat (walks_sub_Xminus hZc) (C.admissible hZΩ hZc)
  -- `d_{n+1}(X) ≤ #(X)`
  have hd : linearSize P.S (P.n + 1) X ≤ ((P.cen X).card : ℝ) - 1 := by
    refine linearSize_le_card (by have := P.hn; omega) hXd hne (fun c hc => ?_) (Set.ext fun y => ?_)
    · rw [← P.side_eq]; exact (P.mem_cen.1 hc).1
    · rw [← P.side_eq]; exact (P.mem_cen_union hZc).symm
  set k : ℝ := ((P.cen X).card : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hB := majorant_nonneg D.hK
  have hC0 : 0 ≤ D.Cdet hG := by unfold DetData.Cdet countND; positivity
  have hkexp : k * Real.exp (-k) ≤ 1 := by
    have := Real.add_one_le_exp k
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos k)]
    linarith
  have he : k * Real.exp (-(D.κ₁ - 1) * k) = (k * Real.exp (-k)) * Real.exp (-(D.κ₁ - 2) * k) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hdk : -(D.κ₁ - 2) * k ≤ -(D.κ₁ - 2) * linearSize P.S (P.n + 1) X := by
    have : 0 ≤ D.κ₁ - 2 := by linarith [D.hκ₁]
    have h3 := mul_le_mul_of_nonneg_left (show linearSize P.S (P.n + 1) X ≤ k by linarith) this
    linarith only [h3]
  calc ‖Ed hG P.hmn D.ω D.K D.Sset (P.cen X) C.r.q1‖ ≤ D.Cdet hG * k * Real.exp (-(D.κ₁ - 1) * k) := h1
    _ = D.Cdet hG * ((k * Real.exp (-k)) * Real.exp (-(D.κ₁ - 2) * k)) := by rw [mul_assoc, he]
    _ ≤ D.Cdet hG * (1 * Real.exp (-(D.κ₁ - 2) * linearSize P.S (P.n + 1) X)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hkexp (Real.exp_le_exp.2 hdk) (Real.exp_pos _).le
          zero_le_one) hC0
    _ = D.Cdet hG * Real.exp (-(D.κ₁ - 2) * linearSize P.S (P.n + 1) X) := by rw [one_mul]

/-- **`lem:pair-terms`(ii), the invariance of `𝖤^d(X; ·)`** under the gauge transformations with values in `G`, at a
pair of `𝔓_X` whose transform lies in `𝔓_X`. -/
theorem EdPair_gauge (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {P : Setting}
    (D : DetData P G) {X : Set (Tor (ellT P.S.L P.S.mT))} (hXΛ : X ⊆ D.Λ)
    (hZc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) X) {q : PairOn (N := N) P.S X}
    (hq : q ∈ space hG P X) (w : Site (SequenceAverages.N0 P.S) → GLN) (hw : ∀ x, w x ∈ G.carrier)
    (hqw : gaugePair P.S w q ∈ space hG P X) :
    EdPair hG P D.ω D.K D.Sset X (gaugePair P.S w q) = EdPair hG P D.ω D.K D.Sset X q := by
  obtain ⟨C⟩ := hq
  obtain ⟨C'⟩ := hqw
  have hZΩ : X ⊆ P.S.Ω (P.n + 1) := hXΛ.trans D.hΛO
  have hle : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  rw [EdPair_eq hGc hconn D.hSE D.Sset hZΩ hZc C', EdPair_eq hGc hconn D.hSE D.Sset hZΩ hZc C]
  have hκ : 1 ≤ D.κ₁ := by have := D.hκ₁; linarith
  have hadm := C.admissible hZΩ hZc
  have hadmw : WalkFamilies.Admissible P.hD P.RW (P.Q G) (Xminus P.T X) (C.r.q1.gauge w) :=
    admissible_QGamXT_gauge hG hle hw hadm
  -- the transform of the quadruple of `q`
  have h1 : Ed hG P.hmn D.ω D.K D.Sset (P.cen X) (C.r.q1.gauge w) = Ed hG P.hmn D.ω D.K D.Sset (P.cen X) C.r.q1 :=
    Ed_gaugeW hG P.hmn P.h4L P.hMwm P.hΩT D.hsep P.hRM D.hK D.hδ (fun ι Φ => D.hKl ι Φ) hκ D.hδM D.Sset (P.cen X)
      (walks_sub_Xminus hZc) hadm w (fun x => hle (hw x)) hadmw
  rw [← h1]
  -- the quadruple of the transformed pair
  have hvok : WalkFamilies.VOk G (C.r.q1.gauge w) := by
    refine ⟨fun μ x => ?_, fun μ ν x => ?_⟩
    · exact G.complexified.mul_mem (G.complexified.mul_mem (hle (hw x)) ((C.r.vok hGc hconn).1 μ x))
        (G.complexified.inv_mem (hle (hw _)))
    · refine (congrArg (Ad (w x)) (C.r.skew μ ν x)).trans ?_
      unfold Ad
      rw [Matrix.mul_neg, Matrix.neg_mul]
      rfl
  have hOk : ∀ Φ Φ' : Quad P.T N, WalkFamilies.VOk G Φ → WalkFamilies.VOk G Φ' →
      WalkFamilies.VOk G ⟨Φ.U, Φ'.K, Φ'.ψ, Φ'.p⟩ := fun Φ Φ' h h' => ⟨h.1, h'.2⟩
  refine Ed_congr_local hG P.hmn D.hSE D.hK.local_quad D.hloc hOk D.Sset (P.cen X) (walks_sub_Xminus hZc) hvok
    (C'.r.vok hGc hconn) hadmw (C'.admissible hZΩ hZc) (fun ν y hy hy' => ?_) fun μ x hx => ?_
  · exact pairConfig_gaugePair P.S q w (c := (ν, y)) ⟨(P.mem_cen_union hZc).1 hy, (P.mem_cen_union hZc).1 hy'⟩
  · replace hx := P.interior_cen hZc hx
    have hJg : (C.r.q1.gauge w).J μ x = Ad (w x) (C.r.q1.J μ x) :=
      congrFun (congrFun (CoreLean.WalkFamilies.J_gauge C.r.q1 w) μ) x
    rw [C'.r.q1_J μ x hx, hJg, C.r.q1_J μ x hx]
    have hb : (μ, x) ∈ supportBondSet P.S (fineSet P.S X) := hx.1
    show (if h : (μ, x) ∈ supportBondSet P.S (fineSet P.S X) then AdF1 w (formValue P.S X q.2) μ x else 0) =
      Ad (w x) (if h : (μ, x) ∈ supportBondSet P.S (fineSet P.S X) then q.2 ⟨(μ, x), h⟩ else 0)
    rw [dif_pos hb, dif_pos hb]
    show Ad (w x) (formValue P.S X q.2 μ x) = Ad (w x) (q.2 ⟨(μ, x), hb⟩)
    exact congrArg (Ad (w x)) (dif_pos hb)

variable (hG)

/-- **`𝖹(X; (𝐔, 𝐉)) := Σ_{c : X_c = X} 𝗓_c(𝐔)`** (`eq:jacobian-polymer`), the sum over the positive bonds `c` of
`T^{(n+1)}`. -/
def ZPair (P : Setting) (X : Set (Tor (ellT P.S.L P.S.mT))) (q : PairOn (N := N) P.S X) : ℂ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)) =>
    Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X), zc hG P c (pairConfig P.S q)

variable {hG}

omit [NeZero N] in
/-- **`𝖹(X; ·) = 0` unless `d_{n+1}(X) ≤ 15`.** -/
theorem ZPair_eq_zero {P : Setting} {X : Set (Tor (ellT P.S.L P.S.mT))} (hX : 15 < linearSize P.S (P.n + 1) X)
    (q : PairOn (N := N) P.S X) : ZPair hG P X q = 0 := by
  refine Finset.sum_eq_zero fun c hc => absurd hX (not_lt.2 ?_)
  rw [← (Finset.mem_filter.1 hc).2]
  exact Xc_linearSize (by have := P.hL; omega) (by have := P.hn; omega) _

/-- **At most `64M⁴` bonds `c` have `X_c = X`.** -/
theorem card_bonds_le (P : Setting) (X : Set (Tor (ellT P.S.L P.S.mT))) :
    (Finset.univ.filter (fun c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)) =>
      Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X)).card ≤ 64 * (P.S.L ^ P.S.mM) ^ 4 := by
  set F := Finset.univ.filter (fun c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)) =>
    Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X) with hF
  rcases F.eq_empty_or_nonempty with h0 | ⟨c₀, hc₀⟩
  · rw [h0]; exact Nat.zero_le _
  have hX : Xc P.S P.n (levelPoint P.S (P.n + 1) c₀.2) = X := (Finset.mem_filter.1 hc₀).2
  have hmn : P.S.mM + (P.n + 1) ≤ P.S.mT + P.S.k := by have := P.S.mM_le; have := P.hn; omega
  have hfin := (Lattices.lat_finite (M := 2 * P.S.L ^ (P.S.mT + P.S.k - (P.S.mM + (P.n + 1))))
    (by have := P.S.Lpos; positivity) (ellT_eq_gridSide P.S hmn)).subset
    (fun d (hd : d ∈ nearCentres (ellT P.S.L P.S.mT) (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1))
      (gridSide P.S (P.S.L ^ P.S.mM) P.n) (levelPoint P.S (P.n + 1) c₀.2)) => hd.1)
  set Y := hfin.toFinset
  have hY16 : Y.card ≤ 16 := Xc_card (by have := P.hL; omega) (by have := P.hn; omega) _ Y
    fun d hd => (Set.Finite.mem_toFinset _).1 hd
  have hYL : ∀ c ∈ Y, c ∈ Lat (ellT P.S.L P.S.mT) (((P.S.L ^ P.S.mM : ℕ) : ℝ) * sp P.S.L P.S.k (P.n + 1)) :=
    fun c hc => ((Set.Finite.mem_toFinset _).1 hc).1
  have hsites := card_sites_cells P.S hmn (by have := P.hn; omega) Y hYL
  -- the first ends lie in `X`
  have hsub : F ⊆ (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ.filter fun z : Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)) =>
      levelPoint P.S (P.n + 1) z ∈ ⋃ c ∈ (Y : Set (Tor (ellT P.S.L P.S.mT))),
        cell (((P.S.L ^ P.S.mM : ℕ) : ℝ) * sp P.S.L P.S.k (P.n + 1)) c) := by
    intro c hc
    have hcX : levelPoint P.S (P.n + 1) c.2 ∈ X := by
      rw [← (Finset.mem_filter.1 hc).2]
      exact Xc_ball P.n _ _ (by rw [dist_self]; exact (gridSide_pos P.S P.S.mM P.n).le)
    rw [← hX] at hcX
    obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hcX
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact Set.mem_iUnion₂.2 ⟨d, (Set.Finite.mem_toFinset _).2 hd, hcd⟩
  calc F.card ≤ ((Finset.univ : Finset (Fin 4)) ×ˢ _).card := Finset.card_le_card hsub
    _ = 4 * _ := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ 4 * (Y.card * (P.S.L ^ P.S.mM) ^ 4) := Nat.mul_le_mul_left _ hsites
    _ ≤ 4 * (16 * (P.S.L ^ P.S.mM) ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hY16)
    _ = 64 * (P.S.L ^ P.S.mM) ^ 4 := by ring

/-- The hypotheses of `zc_props` at a bond with `X_c = X`, for a domain `X ⊂ Ω_{n+1}`. -/
lemma bond_hyps {P : Setting} {X : Set (Tor (ellT P.S.L P.S.mT))} (hXΩ : X ⊆ P.S.Ω (P.n + 1))
    {c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1))} (hc : Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X) :
    IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) X ∧ c ∈ cO P.S P.n ∧
      ∀ z, dist z (levelPoint P.S (P.n + 1) c.2) ≤ gridSide P.S (P.S.L ^ P.S.mM) P.n → z ∈ X := by
  refine ⟨hc ▸ Xc_cubeUnion P.n _, Or.inl (hXΩ ?_), fun z hz => hc ▸ Xc_ball P.n _ z hz⟩
  rw [← hc]
  exact Xc_ball P.n _ _ (by rw [dist_self]; exact (gridSide_pos P.S P.S.mM P.n).le)

/-- **`lem:pair-terms`(ii), the properties of `𝖹(X; ·)`** (see the module documentation): there is `c₀ > 0` (depending
on `L` and `G`) such that, when `c_Γ ≤ c₀`, at a pair of `𝔓_X` with `X ⊂ Ω_{n+1}`: `|𝖹(X; q)| ≤ 22d(M + 1)⁴`; at the real
part `U` of a representative, `A'' ↦ 𝖹(X; e^{ia₀A''}U)` is holomorphic at its form `A'`; and `𝖹(X; ·)` takes the same
value at the gauge transform of the pair by a gauge transformation with values in `G`. -/
theorem zpair_props (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (hN : 1 ≤ N) (L₀ : ℕ)
    (hL₀ : 29 ≤ L₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (P : Setting), P.S.L = L₀ → P.cGam ≤ c₀ → 3 ≤ P.S.R →
    ∀ {X : Set (Tor (ellT P.S.L P.S.mT))}, X ⊆ P.S.Ω (P.n + 1) → ∀ (q : PairOn (N := N) P.S X) (C : RepC hG P q),
      ‖ZPair hG P X q‖ ≤ 22 * (Module.finrank ℝ (JacReal.VR hG) : ℝ) * ((P.S.L ^ P.S.mM : ℕ) + 1 : ℝ) ^ 4 ∧
      AnalyticAt ℂ (fun A'' : XBonds P.S X → Mat => ∑ c ∈ Finset.univ.filter
          (fun c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)) => Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X),
        zc hG P c (AverageHolo.moveC (supportedConfigValue P.S (fineSet P.S X) C.r.U) (aC P.S • formValue P.S X A'')))
        C.r.A' ∧
      ∀ w : Site (SequenceAverages.N0 P.S) → GLN, (∀ x, w x ∈ G.carrier) →
        ZPair hG P X (gaugePair P.S w q) = ZPair hG P X q := by
  obtain ⟨c₀, hc₀, hZ⟩ := zc_props (hG := hG) hGc hconn hN L₀ hL₀
  refine ⟨c₀, hc₀, fun P hPL hcG hR3 X hXΩ q C => ⟨?_, ?_, fun w hw => ?_⟩⟩
  · -- the bound
    set d : ℝ := (Module.finrank ℝ (JacReal.VR hG) : ℝ)
    have hterm : ∀ c ∈ Finset.univ.filter (fun c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)) =>
        Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X), ‖zc hG P c (pairConfig P.S q)‖ ≤ d / 3 := by
      intro c hc
      obtain ⟨hZc, hcO, hball⟩ := bond_hyps hXΩ (Finset.mem_filter.1 hc).2
      exact (hZ P hPL hcG hR3 hXΩ hZc c hcO hball q C).1
    have hcard := card_bonds_le P X
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hM0 : (0 : ℝ) ≤ ((P.S.L ^ P.S.mM : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ‖ZPair hG P X q‖ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)) =>
          Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X), d / 3 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = _ * (d / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((64 * (P.S.L ^ P.S.mM) ^ 4 : ℕ) : ℝ) * (d / 3) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ 22 * d * (((P.S.L ^ P.S.mM : ℕ) : ℝ) + 1) ^ 4 := by
          push_cast
          have h4 : (((P.S.L : ℝ) ^ P.S.mM)) ^ 4 ≤ ((P.S.L : ℝ) ^ P.S.mM + 1) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
          have h64 : 64 * ((P.S.L : ℝ) ^ P.S.mM) ^ 4 * (d / 3) ≤ 22 * d * ((P.S.L : ℝ) ^ P.S.mM) ^ 4 := by
            have hp : 0 ≤ ((P.S.L : ℝ) ^ P.S.mM) ^ 4 := by positivity
            have hdp : 0 ≤ d * ((P.S.L : ℝ) ^ P.S.mM) ^ 4 := mul_nonneg hd0 hp
            have e1 : 64 * ((P.S.L : ℝ) ^ P.S.mM) ^ 4 * (d / 3) = 64 / 3 * (d * ((P.S.L : ℝ) ^ P.S.mM) ^ 4) := by
              ring
            have e2 : 22 * d * ((P.S.L : ℝ) ^ P.S.mM) ^ 4 = 22 * (d * ((P.S.L : ℝ) ^ P.S.mM) ^ 4) := by ring
            linarith only [hdp, e1, e2]
          have h22 : 22 * d * ((P.S.L : ℝ) ^ P.S.mM) ^ 4 ≤ 22 * d * ((P.S.L : ℝ) ^ P.S.mM + 1) ^ 4 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          linarith
  · -- the holomorphy
    refine Finset.analyticAt_fun_sum _ fun c hc => ?_
    obtain ⟨hZc, hcO, hball⟩ := bond_hyps hXΩ (Finset.mem_filter.1 hc).2
    exact (hZ P hPL hcG hR3 hXΩ hZc c hcO hball q C).2.1
  · -- the invariance
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨hZc, hcO, hball⟩ := bond_hyps hXΩ (Finset.mem_filter.1 hc).2
    exact (hZ P hPL hcG hR3 hXΩ hZc c hcO hball q C).2.2 w hw

end PairTerms
end CoreLean
