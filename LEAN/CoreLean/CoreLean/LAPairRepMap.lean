module

public import CoreLean.LANormTransport
public import CoreLean.LAPairPush
public import CoreLean.LADivMap

@[expose] public section

/-! # The representatives of the space of pairs under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The pairs": "The conditions (i)–(iii) of
Definition `def:pair-space` on `X` are bounds, in the unit `a_{n+1}`, at the plaquettes, the bonds, and the sites of `X`,
on the boxes of (i), and of the forms of Definition `def:local-divergence-form`; the grid map carries the cubes of
`π_{n+1}` in `X`, the boxes, the gauge transformations, the forms, the norms, and the moduli ..., so that `τ_*q`
satisfies them on `τ(X)`; it satisfies (iv) by Lemma `lem:derived-grid-maps`". For a union `X` of cubes of a side
`(2h + 1)a₀` with its fine sites in `X̂`, a representative `(U, A')` of a pair `q` on `X` is carried to the
representative `τ_*(U, A')` of `τ_*q` (`pairPush`): the values in `G`, `𝔤^c` and the identity `𝐔 = e^{ia₀A'}U` are
read at corresponding bonds; the plaquette bounds at corresponding plaquettes (`plaq_push`); the suprema and the
Hölder numbers by `LASupMap` and `holderOn_map`; the forms of the second entry are transported (`GridMap.transport`)
and carried by `DivergenceFormsOn.map`. The gauges of the boxes (i) and the derived bounds (iv) of the transported
representative are the hypotheses `hboxes`, `hder`, proved separately (the boxes of `ℝ⁴` and
`lem:derived-grid-maps`) (`pairSpaceRep_push`).
* `formValue_of_mem`, `scv_of_mem`, `xbond_pre`, `plaq_push`, `divForms_toT`, `divForms_toS'`, `pairSpaceRep_push`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal Transports RetainedSmallField LatticePaths
  SequenceOperators RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]

/-- The extension by zero of a form on the bonds of `X` at a bond of `X`. -/
lemma formValue_of_mem (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} (J : XBonds S X → Matrix (Fin N) (Fin N) ℂ)
    (b : XBonds S X) : formValue S X J b.val.1 b.val.2 = J b := by
  unfold formValue
  rw [dif_pos b.2]

/-- The value of a supported configuration at a bond of its support. -/
lemma scv_of_mem (S : SeqDom) {W : Set (Site (SequenceAverages.N0 S))} (U : SupportedConfig S W N)
    (b : supportBondSet S W) : supportedConfigValue S W U b.val.1 b.val.2 = U b := by
  unfold supportedConfigValue
  rw [dif_pos b.2]

namespace WGrid

variable {G : WGrid}

/-- **A bond of `X'` is the image of a bond of `X`.** -/
lemma xbond_pre {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X') (b : XBonds G.T' X') :
    ∃ x, x ∈ bondsOf (fineSet G.T X) (G.τ.σ.symm b.val.1) ∧ G.τ.map x = b.val.2 := by
  have hy : b.val.2 ∈ bondsOf (G.τ.map '' fineSet G.T X) b.val.1 := by rw [hXX']; exact b.2
  obtain ⟨x, hx, hxe⟩ := hy.1
  refine ⟨x, ?_, hxe⟩
  rw [← hxe] at hy
  exact (supportBond_map_iff hXX (hXX hx) (G.τ.σ.symm b.val.1)).1 (by rw [Equiv.apply_symm_apply]; exact hy)

/-- **The holonomies of corresponding plaquettes are equal** for configurations equal at the corresponding bonds of
`X̂`. -/
lemma plaq_push {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (hV : ∀ μ y, y ∈ G.X → V' (G.τ.σ μ) (G.τ.map y) = V μ y) {μ ν : Fin 4}
    {x : Site (SequenceAverages.N0 G.T)} (hx : PlaqIn W μ ν x) :
    plaq V' (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) = plaq V μ ν x := by
  obtain ⟨h0, h1, h2, -⟩ := hx
  rw [plaq_eq, plaq_eq, ← G.τ.map_add_unit G.N3 G.N3' μ (hW h0) (hW h1),
    ← G.τ.map_add_unit G.N3 G.N3' ν (hW h0) (hW h2), hV μ x (hW h0), hV ν _ (hW h1), hV μ _ (hW h2),
    hV ν x (hW h0)]

/-- The forms of a second entry on the step lattice are those on the walk lattice (the same sites, bonds, and units). -/
lemma divForms_toT {GG : GaugeGroup N} {hG : GG.LieInput} {βd : ℝ} {X : Set (Tor (ellT G.S.L G.S.mT))}
    {U : Config N (SequenceAverages.N0 G.S)} {j : ℕ} {γ : ℝ} {J K ψ p}
    (hD : DivergenceFormsOn G.S hG βd X U j γ J K ψ p) : DivergenceFormsOn G.T hG βd X U j γ J K ψ p :=
  ⟨hD.K_mem, hD.ψ_mem, hD.p_mem, hD.eq, hD.K_sup, hD.K_holder, hD.ψ_sup, hD.ψ_holder, hD.p_sup, hD.K_skew⟩

/-- The forms of a second entry on the walk lattice of the second setting are those on its step lattice. -/
lemma divForms_toS' {GG : GaugeGroup N} {hG : GG.LieInput} {βd : ℝ} {X : Set (Tor (ellT G.T'.L G.T'.mT))}
    {U : Config N (SequenceAverages.N0 G.T')} {j : ℕ} {γ : ℝ} {J K ψ p}
    (hD : DivergenceFormsOn G.T' hG βd X U j γ J K ψ p) : DivergenceFormsOn G.S' hG βd X U j γ J K ψ p :=
  ⟨hD.K_mem, hD.ψ_mem, hD.p_mem, hD.eq, hD.K_sup, hD.K_holder, hD.ψ_sup, hD.ψ_holder, hD.p_sup, hD.K_skew⟩

/-- **The representative of the transported pair** (see the module documentation). -/
theorem pairSpaceRep_push {GG : GaugeGroup N} {hG : GG.LieInput} {Q : PairSetting hG G.S} {Q' : PairSetting hG G.S'}
    (hβ : Q'.βd = Q.βd) {h : ℕ} {C : Set (Tor (ellT G.T.L G.T.mT))} {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
    (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T'))
    {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXc : X = cubesOf G.T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C)
    (hXc' : X' = cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    {j : ℕ} (hNj : 4 * (G.T.L ^ j + 2) < SequenceAverages.N0 G.T)
    (hNj' : 4 * (G.T.L ^ j + 2) < SequenceAverages.N0 G.T') {α₀ α₁ γ₀ : ℝ}
    (q r : PairOn (N := N) G.T X) (hrep : PairSpaceRep Q j X α₀ α₁ γ₀ q r.1 r.2)
    (hboxes : ∀ B : CoverGridBox, PairBox G.S' X' j B →
      BoxGauge (G := GG) G.S' (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1) j B
        (boxSide G.S' j B / sp G.S'.L G.S'.k j * Q'.Br * α₀))
    (hder : DerivedBounds G.S' Q'.P Q'.mc Q'.mc_le Q'.m₁_le j X' α₀
      (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1) (pairConfig G.S' (pairPush hXX hXX' q))) :
    PairSpaceRep Q' j X' α₀ α₁ γ₀ (pairPush hXX hXX' q) (pairPush hXX hXX' r).1 (pairPush hXX hXX' r).2 := by
  have hN : 7 ≤ SequenceAverages.N0 G.T := by have := Nat.one_le_pow j G.T.L G.T.Lpos; omega
  have hN' : 7 ≤ SequenceAverages.N0 G.T' := by have := Nat.one_le_pow j G.T.L G.T.Lpos; omega
  have hsp : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  have ha0 : SequenceAverages.a0 G.S' = SequenceAverages.a0 G.S := a0_eq_real
  -- the values of the transported pairs at the images of the sites of `X̂`
  have hq := fun x (hx : x ∈ G.X) μ => pairConfig_push hXX hXX' q hx μ
  have hr := fun x (hx : x ∈ G.X) μ => pairConfig_push hXX hXX' r hx μ
  have hqf := fun x (hx : x ∈ G.X) μ => formValue_push hXX hXX' q hx μ
  have hrf := fun x (hx : x ∈ G.X) μ => formValue_push hXX hXX' r hx μ
  have hplaq : ∀ μ ν {x : Site (SequenceAverages.N0 G.T)}, x ∈ G.X →
      (PlaqIn (fineSet G.T' X') (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) ↔ PlaqIn (fineSet G.T X) μ ν x) := fun μ ν x hx => by
    have := plaqIn_ofs_mapW_iff G.τ hN hN' hXX hx μ (c := 0) (by norm_num) μ ν
    simp only [Pi.single_zero, ofs_zero] at this
    rw [← hXX']; exact this
  have pre : ∀ y ∈ fineSet G.T' X', ∃ x ∈ fineSet G.T X, G.τ.map x = y := fun y hy => by
    rw [← hXX'] at hy; exact hy
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun μ ν y hμν hy => ?_, hboxes, fun b => ?_, ?_, ?_,
    fun μ ν y hμν hy => ?_, ?_, hder⟩
  · -- the second entry in `𝔤^c`
    obtain ⟨x, hx, hxe⟩ := xbond_pre hXX hXX' b
    have e := formValue_of_mem G.T' (pairPush hXX hXX' q).2 b
    have e' := hqf x (hXX hx.1) (G.τ.σ.symm b.val.1)
    rw [Equiv.apply_symm_apply, hxe, e] at e'
    rw [e']
    unfold formValue
    have hb : (G.τ.σ.symm b.val.1, x) ∈ supportBondSet G.T (fineSet G.T X) := hx
    rw [dif_pos hb]
    exact hrep.second_mem _
  · -- `𝐔 = e^{ia₀A'}U`
    obtain ⟨x, hx, hxe⟩ := xbond_pre hXX hXX' b
    have e1 := hq x (hXX hx.1) (G.τ.σ.symm b.val.1)
    have e2 := hr x (hXX hx.1) (G.τ.σ.symm b.val.1)
    have e3 := hrf x (hXX hx.1) (G.τ.σ.symm b.val.1)
    rw [Equiv.apply_symm_apply, hxe, pairConfig, scv_of_mem G.T' (pairPush hXX hXX' q).1 b] at e1
    rw [Equiv.apply_symm_apply, hxe, pairConfig, scv_of_mem G.T' (pairPush hXX hXX' r).1 b] at e2
    rw [Equiv.apply_symm_apply, hxe, formValue_of_mem G.T' (pairPush hXX hXX' r).2 b] at e3
    have hb : (G.τ.σ.symm b.val.1, x) ∈ supportBondSet G.T (fineSet G.T X) := hx
    have hac : PairConcrete.aC G.S' = PairConcrete.aC G.S := G.aC_eq
    rw [e1, e2, e3, hac]
    unfold pairConfig formValue supportedConfigValue
    rw [dif_pos hb, dif_pos hb, dif_pos hb]
    exact hrep.rep _
  · -- the real part in `G`
    obtain ⟨x, hx, hxe⟩ := xbond_pre hXX hXX' b
    have e2 := hr x (hXX hx.1) (G.τ.σ.symm b.val.1)
    rw [Equiv.apply_symm_apply, hxe, pairConfig, scv_of_mem G.T' (pairPush hXX hXX' r).1 b] at e2
    have hb : (G.τ.σ.symm b.val.1, x) ∈ supportBondSet G.T (fineSet G.T X) := hx
    rw [e2]
    unfold pairConfig supportedConfigValue
    rw [dif_pos hb]
    exact hrep.real_mem _
  · -- the plaquettes of the real part
    obtain ⟨x, hx, rfl⟩ := pre y hy.1
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν
    have hμν' : μ ≠ ν := fun h => hμν (congrArg G.τ.σ h)
    have hpx := (hplaq μ ν (hXX hx)).1 hy
    change hs ((plaq (pairConfig G.T' (pairPush hXX hXX' r)) (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
    rw [plaq_push hXX (fun μ y hy => hr y hy μ) hpx, ha0, hsp]
    exact hrep.real_plaq μ ν x hμν' hpx
  · -- the form in `𝔤^c`
    obtain ⟨x, hx, hxe⟩ := xbond_pre hXX hXX' b
    have e := formValue_of_mem G.T' (pairPush hXX hXX' r).2 b
    have e' := hrf x (hXX hx.1) (G.τ.σ.symm b.val.1)
    rw [Equiv.apply_symm_apply, hxe, e] at e'
    rw [e']
    unfold formValue
    have hb : (G.τ.σ.symm b.val.1, x) ∈ supportBondSet G.T (fineSet G.T X) := hx
    rw [dif_pos hb]
    exact hrep.form_mem _
  · -- the supremum of the form
    rw [hsp]
    have := sup1On_map G.τ hN hN' hXX hXX' (A := formValue G.T X r.2)
      (A' := formValue G.T' X' (pairPush hXX hXX' r).2) fun μ y hy => hrf y (hXX hy.1) μ
    rw [show sup1On G.S' X' (formValue G.S' X' (pairPush hXX hXX' r).2) = sup1On G.S X (formValue G.S X r.2)
      from this]
    exact hrep.form_sup
  · -- the covariant differences of the form
    rw [hsp]
    have := supGradOn_map G.τ hN hN' hXX hXX' G.aC_eq (U := pairConfig G.T r)
      (U' := pairConfig G.T' (pairPush hXX hXX' r)) (fun μ y hy => hr y (hXX hy.1) μ)
      (A := formValue G.T X r.2) (A' := formValue G.T' X' (pairPush hXX hXX' r).2) fun ν y hy => hrf y (hXX hy) ν
    rw [show supGradOn G.S' X' (supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1)
        (formValue G.S' X' (pairPush hXX hXX' r).2) =
      supGradOn G.S X (supportedConfigValue G.S (fineSet G.S X) r.1) (formValue G.S X r.2) from this]
    exact hrep.form_grad
  · -- the plaquettes of the pair
    obtain ⟨x, hx, rfl⟩ := pre y hy.1
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν
    have hμν' : μ ≠ ν := fun h => hμν (congrArg G.τ.σ h)
    have hpx := (hplaq μ ν (hXX hx)).1 hy
    change hs ((plaq (pairConfig G.T' (pairPush hXX hXX' q)) (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
    rw [plaq_push hXX (fun μ y hy => hq y hy μ) hpx, ha0, hsp]
    exact hrep.plaq_bound μ ν x hμν' hpx
  · -- the second entry is of the size `γ₀`
    obtain ⟨hγ, K, ψ, p, hD⟩ := hrep.second_size
    refine ⟨hγ, fun μ ν => G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν)), G.τ.transport (fineSet G.T X) 0 ψ,
      fun μ => G.τ.transport (fineSet G.T X) 0 (p (G.τ.σ.symm μ)), ?_⟩
    rw [hβ]
    subst hXc hXc'
    exact divForms_toS' (DivergenceFormsOn.map G.τ hG Q.βd G.hL G.hk G.aC_eq hC hC' hXX hXX' j hNj hNj' γ₀
      (fun μ y hy => hr y (hXX hy.1) μ) (fun μ y hy => hqf y (hXX hy.1.1) μ)
      (fun μ ν y hy => by
        simp only [Equiv.symm_apply_apply]
        exact G.τ.transport_map 0 (K μ ν) hy (hXX hy)) (fun y hy => G.τ.transport_map 0 ψ hy (hXX hy))
      (fun μ y hy => by
        simp only [Equiv.symm_apply_apply]
        exact G.τ.transport_map 0 (p μ) hy.1.1 (hXX hy.1.1)) (divForms_toT hD))

end WGrid

end GridMaps
end CoreLean
