module

public import CoreLean.LASrcTransport
public import CoreLean.LAZSigmaCorr
public import CoreLean.LAPFOps
public import CoreLean.LAA2Lift
public import CoreLean.LAFieldTransport

@[expose] public section

/-! # The operators with parameters of a lift under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "The operators with parameters whose parameters
vanish outside a union `Y₀ ⊂ Y` are the sums of the terms whose sets `X⁺(ω)` lie in `Y^∼ ⊂ Z`, and Lemma
`lem:walk-locality` carries these terms." For a centre `Y_c = ⋃_{c ∈ C} □_c` and the cells `σ` of a lift, both in `Y`,
with the image centre `C' = τ(C)` and cells `σ' = τ(σ)`:
* the fine sites of `Z(σ)` lie in `X̂` when those of the cells of `Y` do (`zSigma_X`), and `τ` maps them onto those of
  `Z'(σ')` (`zSigma_image`: `zSigma_corr` with `ySigma_corr`, `centre_corr`, and `ySigma_image_sub`);
* the three operators of the triple on `Z(σ)` at parameters `t` and on `Z'(σ')` at parameters `t'` which agree at
  corresponding good cells are carried (`paramOps_lift`): `paramOps_centre`, with the operators of the triples those of
  the families by `prop:parameter-field`(ii) in each setting (`hPF`, `hPF'`), the values of these operators vanishing off
  `Z(σ)` (`space_vanish`), the walks with a nonvanishing parameter admissible (they lie in `Y(σ)`, `walk_sub_of_param`,
  inside the fine sites of the cells of `Y`, where the quadruple is admissible), and the quadruples corresponding on them
  (`hE`, the quadruple of the second setting being the transport of the first on `X̂`).
The summability of the three families at the parameters stays a hypothesis. The quadruple of the second setting is
the transport of the first on `X̂` (`QuadCorr`); then it agrees with the transport, about
the sites of a set deep in `X̂`, on the boxes of the radius `4` (`QuadCorr.qBox4`).
The remaining analytic inputs at a lift and its image, the fixed points of the two triples, the summability, and the
smallness of the data and of the force, are collected in `LiftInputs`.
The comparison reads the quadruples only near the cells of `Y`: the forms `K`, `ψ`, `p` may be asked to correspond on a
region `R` only (`QuadCorrR`, `QuadCorrR.qBox4`).
* `QuadCorr`, `QuadCorr.qBox4`, `QuadCorrR`, `QuadCorr.toR`, `QuadCorrR.qBox4`, `zSigma_X`, `zSigma_image`, `paramOps_lift`,
  `LiftInputs`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

variable (G) in
/-- **The averages of `U` near `W` do not depend on the first path**: unless the permutation `σ` of the directions is trivial,
the condition `SGoodC` holds at the sites within `11L^{m_w+n}` fine steps of the fine sites of `W`, for the levels up to their
scales. -/
def BgGood (W : Set (Tor (ellT G.T.L G.T.mT))) (U : Config N (SequenceAverages.N0 G.T)) : Prop :=
  G.τ.σ = 1 ∨ ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ W → ∀ z : Site (SequenceAverages.N0 G.T),
    (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → SGoodC G.T U z (G.T.toDomSeq.sc z + 1)

lemma BgGood.mono {W W₁ : Set (Tor (ellT G.T.L G.T.mT))} {U : Config N (SequenceAverages.N0 G.T)} (h : G.BgGood W U)
    (hW : W₁ ⊆ W) : G.BgGood W₁ U :=
  h.imp_right fun hg x hx => hg x (hW hx)

/-- The condition at the fine sites of `W` themselves. -/
lemma BgGood.at {W : Set (Tor (ellT G.T.L G.T.mT))} {U : Config N (SequenceAverages.N0 G.T)} (h : G.BgGood W U)
    {V X₀ : Set (Site (SequenceAverages.N0 G.T))} (hV : V ⊆ G.T.ef ⁻¹' W) :
    G.τ.σ = 1 ∨ ∀ x ∈ V, SGoodCOn X₀ U x (G.T.toDomSeq.sc x + 1) :=
  h.imp_right fun hg x hx => (hg x (hV hx) x fun i => by
    rw [sub_self, ZMod.valMinAbs_zero, abs_zero]; positivity).on

variable (G) in
/-- **The quadruple of the second setting is the transport of the first on `X̂`**: its four entries at `τ(x)` are those
of the first at `x`, for the sites `x` of `X̂`, the directions permuted by `σ`; and the averages of the real part of the first
near the set `W` do not depend on the first path, unless `σ` is trivial (`BgGood`). -/
def QuadCorr (W : Set (Tor (ellT G.T.L G.T.mT))) (Φ : Quad G.T N) (Φ' : Quad G.T' N) : Prop :=
  (∀ x ∈ G.X, (∀ μ, Φ'.U (G.τ.σ μ) (G.τ.map x) = Φ.U μ x) ∧
    (∀ μ ν, Φ'.K (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) = Φ.K μ ν x) ∧
    Φ'.ψ (G.τ.map x) = Φ.ψ x ∧ (∀ μ, Φ'.p (G.τ.σ μ) (G.τ.map x) = Φ.p μ x)) ∧ G.BgGood W Φ.U

variable (G) in
/-- **The quadruple of the second setting is the transport of the first on a region `R` of `X̂`**: the real parts
correspond at the sites of `X̂`, and the forms `K`, `ψ`, `p` at those of `X̂ ∩ R`; the averages near `W` as in `QuadCorr`. -/
def QuadCorrR (W : Set (Tor (ellT G.T.L G.T.mT))) (R : Set (Site (SequenceAverages.N0 G.T))) (Φ : Quad G.T N)
    (Φ' : Quad G.T' N) : Prop :=
  (∀ x ∈ G.X, (∀ μ, Φ'.U (G.τ.σ μ) (G.τ.map x) = Φ.U μ x) ∧
    (x ∈ R → (∀ μ ν, Φ'.K (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) = Φ.K μ ν x) ∧
      Φ'.ψ (G.τ.map x) = Φ.ψ x ∧ (∀ μ, Φ'.p (G.τ.σ μ) (G.τ.map x) = Φ.p μ x))) ∧ G.BgGood W Φ.U

lemma QuadCorr.mono_set {W W₁ : Set (Tor (ellT G.T.L G.T.mT))} {Φ : Quad G.T N} {Φ' : Quad G.T' N}
    (h : G.QuadCorr W Φ Φ') (hW : W₁ ⊆ W) : G.QuadCorr W₁ Φ Φ' := ⟨h.1, h.2.mono hW⟩

lemma QuadCorrR.mono_set {W W₁ : Set (Tor (ellT G.T.L G.T.mT))} {R : Set (Site (SequenceAverages.N0 G.T))} {Φ : Quad G.T N}
    {Φ' : Quad G.T' N} (h : G.QuadCorrR W R Φ Φ') (hW : W₁ ⊆ W) : G.QuadCorrR W₁ R Φ Φ' := ⟨h.1, h.2.mono hW⟩

/-- Quadruples corresponding on `X̂` correspond on every region. -/
lemma QuadCorr.toR {W : Set (Tor (ellT G.T.L G.T.mT))} {Φ : Quad G.T N} {Φ' : Quad G.T' N} (h : G.QuadCorr W Φ Φ')
    (R : Set (Site (SequenceAverages.N0 G.T))) : G.QuadCorrR W R Φ Φ' :=
  ⟨fun x hx => ⟨(h.1 x hx).1, fun _ => (h.1 x hx).2⟩, h.2⟩

/-- **Quadruples corresponding on `R` agree with the transport on the image of a subset of `X̂ ∩ R`** whose sites lie in `W`. -/
lemma QuadCorrR.eqOn_sub {W : Set (Tor (ellT G.T.L G.T.mT))} {R : Set (Site (SequenceAverages.N0 G.T))} {Φ : Quad G.T N}
    {Φ' : Quad G.T' N} (h : G.QuadCorrR W R Φ Φ') {V : Set (Site (SequenceAverages.N0 G.T))} (hV : V ⊆ G.X ∩ R)
    (hVW : V ⊆ G.T.ef ⁻¹' W) : G.τ.QuadCorr V Φ Φ' := by
  refine ⟨⟨fun y hy => ?_, fun μ y hy _ => ?_, fun μ ν y hy _ _ _ => ?_⟩, h.2.at hVW⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [((h.1 x (hV hx).1).2 (hV hx).2).2.1, (G.τ.transportQuad_map Φ hx (hV hx).1).2.2.1]
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    rw [(h.1 x (hV hx).1).1 μ, ((h.1 x (hV hx).1).2 (hV hx).2).2.2 μ, (G.τ.transportQuad_map Φ hx (hV hx).1).1 μ,
      (G.τ.transportQuad_map Φ hx (hV hx).1).2.2.2 μ]
    exact ⟨rfl, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν
    rw [((h.1 x (hV hx).1).2 (hV hx).2).1 μ ν, (G.τ.transportQuad_map Φ hx (hV hx).1).2.1 μ ν]

/-- **Corresponding quadruples agree with the transport on the image of a subset of `X̂`** whose sites lie in `W`. -/
lemma QuadCorr.eqOn_sub {W : Set (Tor (ellT G.T.L G.T.mT))} {Φ : Quad G.T N} {Φ' : Quad G.T' N} (h : G.QuadCorr W Φ Φ')
    {V : Set (Site (SequenceAverages.N0 G.T))} (hV : V ⊆ G.X) (hVW : V ⊆ G.T.ef ⁻¹' W) : G.τ.QuadCorr V Φ Φ' :=
  (h.toR Set.univ).eqOn_sub (fun _ hx => ⟨hV hx, trivial⟩) hVW

/-- **Quadruples corresponding on `R` agree on the boxes of the radius `4`** about the fine sites of a set `Z` inside a
set `W` whose fine sites have the sites within `11L^{m_w+n}` in `X̂`, if these boxes lie in `R`. -/
lemma QuadCorrR.qBox4 {W₀ : Set (Tor (ellT G.T.L G.T.mT))} {R : Set (Site (SequenceAverages.N0 G.T))} {Φ : Quad G.T N}
    {Φ' : Quad G.T' N} (h : G.QuadCorrR W₀ R Φ Φ') {W Z : Set (Tor (ellT G.T.L G.T.mT))}
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ W → ∀ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X) (hZW : Z ⊆ W)
    (hR : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R) :
    G.QBox4 Z Φ Φ' := by
  intro x hx w hw
  have h8 := (G.eight_lt_N0).1
  have hP : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hz : ofs x w ∈ G.X := hmarg x (hZW hx) _ fun i => by
    rw [vma_ofs_sub x w (fun j => by have := hw j; omega) i]
    linarith only [hw i, hP]
  have hzR := (h.1 _ hz).2 (hR x hx w hw)
  exact ⟨hz, (h.1 _ hz).1, hzR.1, hzR.2.1, hzR.2.2⟩

/-- **Corresponding quadruples agree on the boxes of the radius `4`** about the fine sites of a set `Z` inside a set `W`
whose fine sites have the sites within `11L^{m_w+n}` in `X̂`. -/
lemma QuadCorr.qBox4 {W₀ : Set (Tor (ellT G.T.L G.T.mT))} {Φ : Quad G.T N} {Φ' : Quad G.T' N} (h : G.QuadCorr W₀ Φ Φ')
    {W Z : Set (Tor (ellT G.T.L G.T.mT))}
    (hmarg : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ W → ∀ z : Site (SequenceAverages.N0 G.T),
      (∀ i, |(z i - x i).valMinAbs| ≤ 11 * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → z ∈ G.X) (hZW : Z ⊆ W) :
    G.QBox4 Z Φ Φ' :=
  (h.toR Set.univ).qBox4 hmarg hZW fun _ _ _ _ => trivial

/-- **The fine sites of `Z(σ)` lie in `X̂`.** -/
lemma zSigma_X {C σ Y : Finset (Tor (ellT G.T.L G.T.mT))} (hCY : C ⊆ Y) (hσY : σ ⊆ Y)
    (hYX : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ G.X) :
    G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c)
      (σ : Set (Tor (ellT G.T.L G.T.mT))) ⊆ G.X :=
  ((zSigma_sub_ySigma G.hD _ _ _ _).trans (ySigma_sub_cells _ _ hCY hσY)).trans hYX

/-- **`τ` maps the fine sites of `Z(σ)` onto those of `Z'(σ')`** for the image centre and cells. -/
lemma zSigma_image (hmM : G.S'.mM = G.S.mM) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    {C σ Y : Finset (Tor (ellT G.T.L G.T.mT))} (hCY : C ⊆ Y) (hσY : σ ⊆ Y)
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsm : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hYX : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ G.X)
    {C' σ' : Finset (Tor (ellT G.T'.L G.T'.mT))} (hC' : C' = C.image G.cellMap) (hσ' : σ' = σ.image G.cellMap) :
    G.τ.map '' (G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c)
        (σ : Set (Tor (ellT G.T.L G.T.mT)))) =
      G.T'.ef ⁻¹' ZSigma G.hD' G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c)
        (σ' : Set (Tor (ellT G.T'.L G.T'.mT))) := by
  subst hC' hσ'
  have hYX₁ := (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hσY).trans hYX
  have hYX₂ := ySigma_image_sub hmM hmn hCY hσY (fun c hc => (hY c hc).1) hdeep hsm hsm'
  refine G.zSigma_corr G.S.mM G.n G.S'.mM G.n _ _ _ _ hYX₁ hYX₂ ?_
  have hcorr := centre_corr hmM (C := C) fun c hc => hY c (hCY hc)
  have hσg : ∀ c ∈ σ, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X :=
    fun c hc => hY c (hσY hc)
  rw [hmM] at hcorr ⊢
  exact G.ySigma_corr G.S.mM G.n _ _ σ hσg hcorr

/-- **The operators of the triples of a lift and of its image are carried** (see the module documentation). -/
theorem paramOps_lift (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type}
    {ωH : IH → RWalk G.hD RW}
    {KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {ω0 : I0 → RWalk G.hD RW}
    {K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {ωT : IT → RWalk G.hD RW}
    {KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {ωH' : IH' → RWalk G.hD' RW}
    {KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    {ω0' : I0' → RWalk G.hD' RW}
    {K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    {ωT' : IT' → RWalk G.hD' RW}
    {KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn'' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    {C σ Y : Finset (Tor (ellT G.T.L G.T.mT))} (hCY : C ⊆ Y) (hσY : σ ⊆ Y)
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (hdeep : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hsm : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hYX : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ G.X)
    {C' σ' : Finset (Tor (ellT G.T'.L G.T'.mT))} (hC' : C' = C.image G.cellMap) (hσ' : σ' = σ.image G.cellMap)
    (hZX : G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c)
      (σ : Set (Tor (ellT G.T.L G.T.mT))) ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' ZSigma G.hD G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c)
        (σ : Set (Tor (ellT G.T.L G.T.mT)))) =
      G.T'.ef ⁻¹' ZSigma G.hD' G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c)
        (σ' : Set (Tor (ellT G.T'.L G.T'.mT))))
    (hPF : PFConclusions hG G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) κp β B δ θ ccube cE γ RX
      ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hPF' : PFConclusions hG G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c) κp β B δ θ ccube cE γ RX
      ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉ a₃ a₅)
    (hσP : (σ : Set (Tor (ellT G.T.L G.T.mT))) ⊆
      paramCubes (S := G.T) G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c))
    (hσP' : (σ' : Set (Tor (ellT G.T'.L G.T'.mT))) ⊆
      paramCubes (S := G.T') G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v') (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadmQ' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ β)
      (G.T'.ef ⁻¹' (⋃ c ∈ Y.image G.cellMap, cell (piSide (S := G.T') G.S'.mM G.n) c)) (Quad.move U' v'))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hE : G.τ.QuadCorr (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v)
      (Quad.move U' v'))
    (t : σ → ℂ) (t' : σ' → ℂ) (ht : ∀ c, ‖t c‖ < Real.exp κp) (ht' : ∀ c, ‖t' c‖ < Real.exp κp)
    (hst : ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n), crd G.T 0 c ∈ G.X →
      extendParam σ' t' (G.cellMap c) = extendParam σ t c)
    (hsumH : ∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n
        (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι =>
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ωH ι) •
        KH ι (Quad.move U v) (extRows (ZSigma G.hD G.S.mM G.n
          (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν))
    (hsum0 : ∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n
        (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι =>
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ω0 ι) •
        K0 ι (Quad.move U v) (extRows (ZSigma G.hD G.S.mM G.n
          (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν))
    (hsumT : ∀ g : retainedTripleFineSpace (S := G.T) hG (ZSigma G.hD G.S.mM G.n
        (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (σ : Set (Tor (ellT G.T.L G.T.mT)))), Summable fun ι =>
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ωT ι) •
        KT ι (Quad.move U v) (0, 0, g.val)) :
    (∀ ν, (paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c)
          (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c)
          ωH' KH' ω0' K0' ωT' KT' (extendParam σ' t') (Quad.move U' v')).H (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n
            (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c) (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) ν) =
      spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n
          (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n
          (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H ν)) ∧
    (∀ ν, (paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c)
          (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c)
          ωH' KH' ω0' K0' ωT' KT' (extendParam σ' t') (Quad.move U' v')).H₀ (zRowMap (Z' := ZSigma G.hD' G.S'.mM G.n
            (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c) (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) ν) =
      spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n
          (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n
          (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀ ν)) ∧
    (∀ gg, (paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c)
          (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) G.S'.mM G.n (⋃ c ∈ C', cell (piSide (S := G.T') G.S'.mM G.n) c)
          ωH' KH' ω0' K0' ωT' KT' (extendParam σ' t') (Quad.move U' v')).green (spaceMap hG hZX hZZ gg) =
      spaceMap hG hZX hZZ ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n
          (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n
          (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) ωH KH ω0 K0 ωT KT (extendParam σ t)
            (Quad.move U v)).green gg)) := by
  subst hC' hσ'
  have hYX₁ := (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hσY).trans hYX
  have hYX₂ := ySigma_image_sub hmM hmn hCY hσY (fun c hc => (hY c hc).1) hdeep hsm hsm'
  -- the operators of the triples are those of the families (`prop:parameter-field`(ii))
  obtain ⟨hii, -⟩ := hPF σ hσP U t v hv hs
    (admissible_mono hadmQ (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hσY)) ht
  obtain ⟨hii', -⟩ := hPF' (σ.image G.cellMap) hσP' U' t' v' hv' hs'
    (admissible_mono hadmQ' (ySigma_sub_cells (T := G.T') G.S'.mM G.n
      (Finset.image_subset_image (f := G.cellMap) hCY) (Finset.image_subset_image (f := G.cellMap) hσY))) ht'
  -- the walks with a nonvanishing parameter lie in the fine sites of the cells of `Y`
  have hsub : ∀ {I : Type} (ω : I → RWalk G.hD RW) (ι : I),
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ω ι) ≠ 0 →
        (ω ι).X ⊆ G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) := fun ω ι h =>
    walk_sub_of_param hmn (ySigma_sub_cells (T := G.T) G.S.mM G.n hCY hσY) (ω ι) h
  have hEq : ∀ {I : Type} (ω : I → RWalk G.hD RW) (ι : I),
      walkParam G.S.mM G.n (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM G.n) c) (extendParam σ t) (ω ι) ≠ 0 →
        G.τ.QuadCorr (ω ι).X (Quad.move U v) (Quad.move U' v') := fun ω ι h => by
    have hX : (ω ι).X ⊆ G.X := (hsub ω ι h).trans hYX
    exact hE.mono (hsub ω ι h) hX
  refine paramOps_centre hG hFH hF0 hFT hmM hvd hdN hdN' hmn hmn'' hXcell hsmw (C := C) (fun c hc => hY c (hCY hc))
    t t' hst hYX₁ hYX₂ hZX hZZ (Quad.move U v) (Quad.move U' v')
    ⟨_, hii.1, hii.2.1, hii.2.2.1⟩ ⟨_, hii'.1, hii'.2.1, hii'.2.2.1⟩
    (fun ι h => admissible_mono hadm𝔔 (hsub ωH ι h)) (fun ι h => admissible_mono hadm𝔔 (hsub ω0 ι h))
    (fun ι h => admissible_mono hadm𝔔 (hsub ωT ι h)) (hEq ωH) (hEq ω0) (hEq ωT) hsumH hsum0 hsumT
    (fun ν μ x hx => ?_) (fun ν μ x hx => ?_) (fun g μ x hx => ?_)
  · rw [← hii.1 ν]; exact space_vanish hG _ μ x hx
  · rw [← hii.2.1 ν]; exact space_vanish hG _ μ x hx
  · rw [← hii.2.2.1 g]; exact space_vanish hG _ μ x hx

variable (G) in
/-- **The analytic inputs at a lift and at its image**, for the centre `Yc`, the cells `σ`, and the parameters `p` of a lift
of the first setting and `Yc'`, `σ'`, `p'` of the second, at the quadruples `Φ`, `Φ'` and the function `B`: the conclusions
of `prop:triple-set` at the two triples (`pf_fixedPoints_at`, with one set of constants), the summability of the three
families at the parameters, the smallness of the data `𝔟(Φ; B)`, `0` and of the force (the hypotheses of
`paramField_transport`). -/
def LiftInputs (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type} (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (c₄ κ κ' Bc a₅ : ℝ) (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n)) (rM g : ℝ) (Φ : Quad G.T N) (Φ' : Quad G.T' N)
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (Yc : Set (Tor (ellT G.T.L G.T.mT))) (σ : Finset (Tor (ellT G.T.L G.T.mT))) (p : Tor (ellT G.T.L G.T.mT) → ℂ)
    (Yc' : Set (Tor (ellT G.T'.L G.T'.mT))) (σ' : Finset (Tor (ellT G.T'.L G.T'.mT)))
    (p' : Tor (ellT G.T'.L G.T'.mT) → ℂ) : Prop :=
  (∃ (β θ γ C₇ : ℝ)
    (D : ℂ × retainedTripleFineSpace (S := G.T) hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
      (retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
        Matrix (Fin N) (Fin N) ℂ))
    (D' : ℂ × retainedTripleFineSpace (S := G.T') hG
        (ZSigma G.hD' G.S'.mM G.n Yc' (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) →
      (retainedTripleSetRows (S := G.T') (ZSigma G.hD' G.S'.mM G.n Yc' (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) →
        Matrix (Fin N) (Fin N) ℂ)),
    RetainedTripleSetFixedPointsAtD (S := G.T) hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT))))
      (0 : ℂ) (fun _ => Φ.U) (fun _ => (Φ.K, Φ.ψ, Φ.p))
      (fun _ => paramTripleOps hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n Yc
        ωH KH ω0 K0 ωT KT p Φ) β Bc θ γ c₄ κ κ' a₅ C₇ D ∧
    RetainedTripleSetFixedPointsAtD (S := G.T') hG
      (ZSigma G.hD' G.S'.mM G.n Yc' (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) (0 : ℂ) (fun _ => Φ'.U)
      (fun _ => (Φ'.K, Φ'.ψ, Φ'.p))
      (fun _ => paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n Yc' (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) G.S'.mM G.n
        Yc' ωH' KH' ω0' K0' ωT' KT' p' Φ') β Bc θ γ c₄ κ κ' a₅ C₇ D') ∧
  (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
      Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc p (ωH ι) •
    KH ι Φ (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
  (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
      Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc p (ω0 ι) •
    K0 ι Φ (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
  (∀ g : retainedTripleFineSpace (S := G.T) hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))),
    Summable fun ι => walkParam G.S.mM G.n Yc p (ωT ι) • KT ι Φ (0, 0, g.val)) ∧
  landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
    ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n Yc
      ωH KH ω0 K0 ωT KT p Φ).H₀ (rowsOf (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B))).val ≤ a₅ ∧
  landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
    ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n Yc
      ωH KH ω0 K0 ωT KT p Φ).H₀ (rowsOf (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT))))
        (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ))).val ≤ a₅ ∧
  landauFieldNorm (S := G.T) Φ.U (fun _ => 1)
    ((paramTripleOps hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n Yc
      ωH KH ω0 K0 ωT KT p Φ).green (retainedTripleCompress (S := G.T) hG
        (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT))))
        (retainedTripleSource (S := G.T) Φ.U (Φ.K, Φ.ψ, Φ.p)))).val ≤ a₅ / 4

end WGrid
end GridMaps
end CoreLean
