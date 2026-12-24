module

public import CoreLean.UnitFormData
public import CoreLean.UnitFormHolo
public import CoreLean.GridU8

@[expose] public section

/-! # The operators `Ĉ` and `ĝ` of the unit form on the data under grid maps

A bond of the layers with its first end in `X` has the scale `n` (`lbond_scale`) and is the bond `lbOf b` carried by a
bond `b = (μ, z)` of `𝖻(𝒪)` with `upN z` its first end (`lbond_lbOf`); its image under `τ` is the bond carried by
`(μ, τₙz)` (`lbMap_lbOf`). So the transport of data reads, at the bond carried by `(ν, τₙw)`, the data at the bond
carried by `(ν, w)` (`tD_lbOf`), the forms `R_{𝖻(𝒪)}` of the data and of their transport agree near `z` and `τₙz`
(`formOfData_corr`), and `Ĉ = liftF ∘ C ∘ R_{𝖻(𝒪)}` and `ĝ = liftF ∘ 𝒢 ∘ R_{𝖻(𝒪)}` at the image bond are the values at
the bond (`chat_tr`, `ghat_tr`, from `CmapV_tr` and `g2op_tr`).
* `initialFine_lbOf`, `WGrid.lbMap_lbOf`, `WGrid.lbond_lbOf`, `WGrid.tD_lbOf`, `WGrid.formOfData_corr`,
  `WGrid.chat_tr`, `WGrid.ghat_tr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths MultiscaleAverages SequenceAverages SequenceIndex Blocks RetainedUnit
  BlockFormDirichlet.LayerBump

variable {N : ℕ}

/-- **The first end of the bond carried by `b ∈ 𝖻(𝒪)` is the fine site of `b₋`.** -/
lemma initialFine_lbOf (S : SeqDom) {n : ℕ} (hn : n < S.k) (b : Fin 4 × Site (nn (hS S) S.mT S.k n))
    (hb : b ∈ bO S n) :
    initialFine (oldSeq S n) (WalkFamilies.lbOf hn b hb) = upN (hS S) S.mT S.k n b.2 := by
  show crd (oldSeq S n) 0 (RetainedGauge.levelPoint S n b.2) = _
  rw [levelPoint_eq_ef S hn.le]
  exact crd_zero_emb (oldSeq S n) _

/-- A bond of the layers carrying a bond of `𝖻(𝒪)` has the scale `n`. -/
lemma fromBO_scale {S : SeqDom} {n : ℕ} {c : LBond (oldSeq S n)} (h : RetainedUnit.FromBO S n c) : c.1.1 = n := by
  obtain ⟨b, -, hbc⟩ := h
  exact (congrArg Prod.fst hbc).symm

/-- **A bond of the layers carries a bond of `𝖻(𝒪)` exactly when the bond with its triple lies in `𝖻(𝒪)`.** -/
lemma fromBO_iff {S : SeqDom} {n : ℕ} {c : LBond (oldSeq S n)} {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hbc : ((n, RetainedGauge.levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) :
    RetainedUnit.FromBO S n c ↔ b ∈ bO S n := by
  constructor
  · rintro ⟨b', hb', hb'c⟩
    have e : b' = b := WalkFamilies.bond_eq_of_triple (hb'c.trans hbc.symm)
    rw [← e]
    exact hb'
  · intro hb
    exact ⟨b, hb, hbc⟩

/-- `Ĉ` vanishes at the bonds of the layers which carry no bond of `𝖻(𝒪)`. -/
lemma chat_of_not [NeZero N] {S : SeqDom} {n : ℕ} (V : Config N (nn (hS S) S.mT S.k n))
    (g : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) {c : LBond (oldSeq S n)}
    (h : ¬ RetainedUnit.FromBO S n c) : WalkFamilies.chat S n V g c = 0 :=
  WalkFamilies.liftFL_of_not h _

/-- `ĝ` vanishes at the bonds of the layers which carry no bond of `𝖻(𝒪)`. -/
lemma ghat_of_not [NeZero N] {S : SeqDom} {n : ℕ} (V : Config N (nn (hS S) S.mT S.k n))
    (g : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) {c : LBond (oldSeq S n)}
    (h : ¬ RetainedUnit.FromBO S n c) : WalkFamilies.ghat S n V g c = 0 :=
  WalkFamilies.liftFL_of_not h _

namespace WGrid

variable (G : WGrid)

/-- **`𝖻(𝒪)` corresponds under `τₙ`** at a bond whose two ends have their fine sites in `X`. -/
lemma bO_corr {w : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hw : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X) (ν : Fin 4)
    (hwe : upN (hS G.T) G.T.mT G.T.k G.n (ofs w (Pi.single ν 1)) ∈ G.X) :
    (G.τ.σ ν, G.τn w) ∈ bO G.S' G.n ↔ (ν, w) ∈ bO G.S G.n := by
  have hh1 := G.hS_pos
  have he1 : ∀ i, |(Pi.single ν (1 : ℤ) : Fin 4 → ℤ) i| ≤ ((hS G.T : ℕ) : ℤ) := fun i =>
    (abs_single_le_one ν i (c := 1) (by simp)).trans (by exact_mod_cast hh1)
  obtain ⟨hs, hs'⟩ := G.small_off _ he1
  have hτe := G.τn_ofs _ hw hwe hs hs'
  have e' : ((G.τn w : Site (nn (hS G.S') G.S'.mT G.S'.k G.n)) + unit _ (G.τ.σ ν)) = G.τn (ofs w (Pi.single ν 1)) :=
    (add_unit_eq_ofs _ (G.τ.σ ν)).trans ((congrArg (ofs (G.τn w)) (single_comp_symm G.τ.σ ν 1)).symm.trans hτe.symm)
  have e : ((w : Site (nn (hS G.S) G.S.mT G.S.k G.n)) + unit _ ν) = ofs w (Pi.single ν 1) := add_unit_eq_ofs _ ν
  have h2 := G.stepO_corr hwe
  exact or_congr (G.stepO_corr hw)
    ((congrArg (fun p => RetainedGauge.levelPoint G.S' G.n p ∈ stepO G.S' G.n) e').to_iff.trans
      (h2.trans (congrArg (fun p => RetainedGauge.levelPoint G.S G.n p ∈ stepO G.S G.n) e).to_iff.symm))

/-- **The image of the bond carried by `(ν, w)` is the bond carried by `(ν, τₙw)`.** -/
lemma lbMap_lbOf {w : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hw : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X)
    (ν : Fin 4) (hb : (ν, w) ∈ bO G.S G.n) (hb' : (G.τ.σ ν, G.τn w) ∈ bO G.S' G.n)
    (hX : initialFine G.T (WalkFamilies.lbOf G.hn (ν, w) hb) ∈ G.X) :
    G.lbMap (WalkFamilies.lbOf G.hn (ν, w) hb) hX = WalkFamilies.lbOf G.hn' (G.τ.σ ν, G.τn w) hb' := by
  apply Subtype.ext
  show ((G.n, G.T'.ef (G.τ.map (initialFine G.T (WalkFamilies.lbOf G.hn (ν, w) hb))), G.τ.σ ν) :
      ℕ × Tor (ellT G.T'.L G.T'.mT) × Fin 4) = (G.n, RetainedGauge.levelPoint G.S' G.n (G.τn w), G.τ.σ ν)
  have e1 : initialFine G.T (WalkFamilies.lbOf G.hn (ν, w) hb) = upN (hS G.T) G.T.mT G.T.k G.n w :=
    initialFine_lbOf G.S G.hn (ν, w) hb
  rw [e1, levelPoint_eq_ef G.S' G.n_le_kT' (G.τn w)]
  exact congrArg (fun p => ((G.n, p, G.τ.σ ν) : ℕ × Tor (ellT G.T'.L G.T'.mT) × Fin 4))
    (congrArg G.T'.ef (G.upN_τn hw)).symm

/-- The first end of the bond carried by `(ν, w)` is in `X`. -/
lemma initialFine_lbOf_mem {w : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (hw : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X)
    (ν : Fin 4) (hb : (ν, w) ∈ bO G.S G.n) : initialFine G.T (WalkFamilies.lbOf G.hn (ν, w) hb) ∈ G.X := by
  have e1 : initialFine G.T (WalkFamilies.lbOf G.hn (ν, w) hb) = upN (hS G.T) G.T.mT G.T.k G.n w :=
    initialFine_lbOf G.S G.hn (ν, w) hb
  rw [e1]
  exact hw

/-- **The transport of data at the bond carried by `(ν, τₙw)`** is the data at the bond carried by `(ν, w)`. -/
lemma tD_lbOf (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) {w : Site (nn (hS G.T) G.T.mT G.T.k G.n)}
    (hw : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X) (ν : Fin 4) (hb : (ν, w) ∈ bO G.S G.n)
    (hb' : (G.τ.σ ν, G.τn w) ∈ bO G.S' G.n) :
    G.transportD f (WalkFamilies.lbOf G.hn' (G.τ.σ ν, G.τn w) hb') =
      f (WalkFamilies.lbOf G.hn (ν, w) hb) := by
  rw [← G.lbMap_lbOf hw ν hb hb' (G.initialFine_lbOf_mem hw ν hb)]
  exact G.transportD_map f _ _

/-- **A bond of the layers of the scale `n` with its first end in `X` has the triple of a bond `(μ, z)` of `T^{(n)}`**,
whose fine site is the first end, and its image has the triple of `(μ, τₙz)`. -/
lemma lbond_lbOf (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) (hsc : c.1.1 = G.n) :
    ∃ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), ∃ hz : upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c,
      ((G.n, RetainedGauge.levelPoint G.S G.n z, c.1.2.2) : ℕ × Tor (ellT G.S.L G.S.mT) × Fin 4) = c.1 ∧
      ((G.n, RetainedGauge.levelPoint G.S' G.n (G.τn z), G.τ.σ c.1.2.2) : ℕ × Tor (ellT G.S'.L G.S'.mT) × Fin 4) =
        (G.lbMap c hc).1 := by
  have hlat := G.lbond_inLat c
  rw [hsc] at hlat
  have hz : upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n (G.T.ef (initialFine G.T c))) = initialFine G.T c :=
    upN_crd G.T G.n G.n_le_kT _ hlat
  refine ⟨crd G.T G.n (G.T.ef (initialFine G.T c)), hz, ?_, ?_⟩
  · have e : RetainedGauge.levelPoint G.S G.n (crd G.T G.n (G.T.ef (initialFine G.T c))) = c.1.2.1 :=
      (levelPoint_eq_ef G.S G.n_le_kT _).trans
        ((congrArg G.T.ef hz).trans (ef_initialFine G.T c))
    exact Prod.ext hsc.symm (Prod.ext e rfl)
  · have hzX : upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n (G.T.ef (initialFine G.T c))) ∈ G.X := by
      rw [hz]; exact hc
    have e : RetainedGauge.levelPoint G.S' G.n (G.τn (crd G.T G.n (G.T.ef (initialFine G.T c)))) =
        G.T'.ef (G.τ.map (initialFine G.T c)) :=
      (levelPoint_eq_ef G.S' G.n_le_kT' _).trans
        (congrArg G.T'.ef ((G.upN_τn hzX).trans (congrArg G.τ.map hz)))
    exact Prod.ext hsc.symm (Prod.ext e rfl)

/-- **A bond of the layers with its first end in `X` carries a bond of `𝖻(𝒪)` exactly when its image does**, when
the second end of the bond of `T^{(n)}` has its fine site in `X`. -/
lemma fromBO_map_iff (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hze : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
      upN (hS G.T) G.T.mT G.T.k G.n (ofs z (Pi.single c.1.2.2 1)) ∈ G.X) :
    RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c := by
  by_cases hsc : c.1.1 = G.n
  · obtain ⟨z, hz, hcz, hcz'⟩ := G.lbond_lbOf c hc hsc
    have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by rw [hz]; exact hc
    rw [fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap c hc) (b := (G.τ.σ c.1.2.2, G.τn z)) hcz',
      fromBO_iff (S := G.S) (n := G.n) (c := c) (b := (c.1.2.2, z)) hcz]
    exact G.bO_corr hzX c.1.2.2 (hze z hz)
  · exact iff_of_false (fun h => hsc (fromBO_scale (S := G.S') (n := G.n) (c := G.lbMap c hc) h))
      (fun h => hsc (fromBO_scale (S := G.S) (n := G.n) (c := c) h))

variable [NeZero N]

/-- **The forms `R_{𝖻(𝒪)}` of the transported data and of the data agree near corresponding sites.** -/
lemma formOfData_corr (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) {z : Site (nn (hS G.T) G.T.mT G.T.k G.n)}
    (R : ℕ) (hX : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ))) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f) (G.τ.σ ν) (ofs (G.τn z) (v ∘ G.τ.σ.symm)) =
        WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f ν (ofs z v) := by
  intro v hv ν
  have hz : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hX 0 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity)
    rwa [ofs_zero] at this
  have hv1 : ∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ) := fun i => by have := hv i; push_cast; omega
  have hw := hX v hv1
  have hwe : upN (hS G.T) G.T.mT G.T.k G.n (ofs (ofs z v) (Pi.single ν 1)) ∈ G.X := by
    rw [ofs_ofs]
    refine hX _ fun i => ?_
    have h1 := hv i
    have h2 : |(Pi.single ν (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := abs_single_le_one ν i (c := 1) (by simp)
    rw [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (by omega)
  have hτ := G.τn_ofs v hz hw (hsm v hv1).1 (hsm v hv1).2
  have hc := G.bO_corr hw ν hwe
  have e0 : WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f) (G.τ.σ ν) (ofs (G.τn z) (v ∘ G.τ.σ.symm)) =
      WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f) (G.τ.σ ν) (G.τn (ofs z v)) :=
    congrArg (fun w => WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) (G.transportD f) (G.τ.σ ν) w) hτ.symm
  by_cases hb : (ν, ofs z v) ∈ bO G.S G.n
  · have hb' := hc.2 hb
    have h1 := WalkFamilies.formOfDataL_of_mem G.hn (subset_refl _) f hb
    have h2 := WalkFamilies.formOfDataL_of_mem G.hn' (subset_refl _) (G.transportD f) hb'
    have h3 := G.tD_lbOf f hw ν hb hb'
    exact e0.trans (h2.trans (h3.trans h1.symm))
  · have hb' : (G.τ.σ ν, G.τn (ofs z v)) ∉ bO G.S' G.n := fun h => hb (hc.1 h)
    have h1 := WalkFamilies.formOfDataL_of_not (S := G.S) (n := G.n) f hb
    have h2 := WalkFamilies.formOfDataL_of_not (S := G.S') (n := G.n) (G.transportD f) hb'
    exact e0.trans (h2.trans h1.symm)

/-- **`Ĉ` at the image of a bond is `Ĉ` at the bond** on the transported data, at a bond of the layers carried by
`(μ, z)` where the hypotheses of `CmapV_tr` hold. -/
theorem chat_tr {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (R : ℕ) (hR : 8 * hS G.T + 2 ≤ R)
    (hX : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + hS G.T + 1 : ℕ) : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + hS G.T + 1 : ℕ) : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)))
    (hA : AgreeP G.τ.σ U U' (initialFine G.T c) (G.τ.map (initialFine G.T c)) (radL (hS G.T) G.n R))
    (hnn : 2 * ((7 * hS G.T + 2 : ℕ) : ℤ) < (nn (hS G.T) G.T.mT G.T.k G.n : ℤ))
    (hnn' : 2 * ((7 * hS G.T + 2 : ℕ) : ℤ) < (nn (hS G.T') G.T'.mT G.T'.k G.n : ℤ)) :
    WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f) (G.lbMap c hc) =
      WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c := by
  by_cases hsc : c.1.1 = G.n
  swap
  · -- a bond of another scale carries no bond of `𝖻(𝒪)`, nor does its image
    have h1 : ¬ RetainedUnit.FromBO G.S G.n c := fun h => hsc (fromBO_scale (S := G.S) (n := G.n) (c := c) h)
    have h2 : ¬ RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) := fun h => hsc (fromBO_scale (S := G.S') (n := G.n) (c := G.lbMap c hc) h)
    exact (chat_of_not _ _ h2).trans (chat_of_not _ _ h1).symm
  obtain ⟨z, hz, hcz, hcz'⟩ := G.lbond_lbOf c hc hsc
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by rw [hz]; exact hc
  have hze : upN (hS G.T) G.T.mT G.T.k G.n (ofs z (Pi.single c.1.2.2 1)) ∈ G.X :=
    hX z hz _ fun i => (abs_single_le_one c.1.2.2 i (c := 1) (by simp)).trans (by push_cast; omega)
  have hbc := G.bO_corr hzX c.1.2.2 hze
  by_cases hb : (c.1.2.2, z) ∈ bO G.S G.n
  swap
  · -- the bond `(μ, z)` lies outside `𝖻(𝒪)`, and so does `(μ, τₙz)`
    have hb' : (G.τ.σ c.1.2.2, G.τn z) ∉ bO G.S' G.n := fun h => hb (hbc.1 h)
    have h1 : ¬ RetainedUnit.FromBO G.S G.n c := fun h =>
      hb ((fromBO_iff (S := G.S) (n := G.n) (c := c) (b := (c.1.2.2, z)) hcz).1 h)
    have h2 : ¬ RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) := fun h =>
      hb' ((fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap c hc) (b := (G.τ.σ c.1.2.2, G.τn z)) hcz').1 h)
    exact (chat_of_not _ _ h2).trans (chat_of_not _ _ h1).symm
  have hb' := hbc.2 hb
  have hcz0 : WalkFamilies.lbOf G.hn (c.1.2.2, z) hb = c := Subtype.ext hcz
  have hX' := hX z hz
  have hR' : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ)) → ∀ i, |v i| ≤ ((R + hS G.T + 1 : ℕ) : ℤ) :=
    fun v hv i => by have := hv i; push_cast at this ⊢; omega
  have hmap : G.lbMap c hc = WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) (hb') := by
    have := G.lbMap_lbOf hzX c.1.2.2 hb hb' (G.initialFine_lbOf_mem hzX c.1.2.2 hb)
    rw [← this]
    congr 1
    exact hcz0.symm
  have h1 : ∀ g : LBond (oldSeq G.S' G.n) → Matrix (Fin N) (Fin N) ℂ,
      WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) g
        (WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) (hb')) =
      CmapV G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) g)
        (G.τ.σ c.1.2.2) (G.τn z) := fun g => WalkFamilies.liftFL_lbOf G.hn' (hb') _
  have h2 : ∀ g : LBond (oldSeq G.S G.n) → Matrix (Fin N) (Fin N) ℂ,
      WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) g
        (WalkFamilies.lbOf G.hn (c.1.2.2, z) (hb)) =
      CmapV G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) g)
        c.1.2.2 z := fun g => WalkFamilies.liftFL_lbOf G.hn (hb) _
  rw [hmap, h1 (G.transportD f)]
  calc _ = CmapV G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f)
        c.1.2.2 z := by
        rw [← hz] at hA
        exact G.CmapV_tr z R hR hX' hsm hA hnn hnn' _ _
          (G.formOfData_corr f R (fun v hv => hX' v (hR' v hv)) (fun v hv => hsm v (hR' v hv))) c.1.2.2
    _ = WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f
        (WalkFamilies.lbOf G.hn (c.1.2.2, z) (hb)) := (h2 f).symm
    _ = _ := congrArg (WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f) hcz0

/-- **`ĝ` at the image of a bond is `ĝ` at the bond** on the transported data, at a bond of the layers carried by
`(μ, z)` where the hypotheses of `g2op_tr` hold. -/
theorem ghat_tr {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (R : ℕ) (hR : 8 * hS G.T + 2 ≤ R)
    (hX : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)))
    (hO2 : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) →
      (G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n (ofs z v)) ∈ G.S.Ω (G.n + 2) ↔
        G.S'.ef (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (ofs z v))) ∈ G.S'.Ω (G.n + 2)))
    (hA : AgreeP G.τ.σ U U' (initialFine G.T c) (G.τ.map (initialFine G.T c)) (radL (hS G.T) G.n R))
    (hnn : 2 * (R : ℤ) < (nn (hS G.T) G.T.mT G.T.k G.n : ℤ))
    (hnn' : 2 * (R : ℤ) < (nn (hS G.T') G.T'.mT G.T'.k G.n : ℤ))
    (hg : G.τ.σ = 1 ∨ ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → G.S.ef (upN (hS G.T) G.T.mT G.T.k G.n (ofs z v)) ∈ G.S.Ω (G.n + 1) →
        LevGood (hS G.T) G.T.mT G.T.k U (upN (hS G.T) G.T.mT G.T.k G.n (ofs z v)) (G.n + 1)) :
    WalkFamilies.ghat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD f) (G.lbMap c hc) =
      WalkFamilies.ghat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f c := by
  by_cases hsc : c.1.1 = G.n
  swap
  · -- a bond of another scale carries no bond of `𝖻(𝒪)`, nor does its image
    have h1 : ¬ RetainedUnit.FromBO G.S G.n c := fun h => hsc (fromBO_scale (S := G.S) (n := G.n) (c := c) h)
    have h2 : ¬ RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) := fun h => hsc (fromBO_scale (S := G.S') (n := G.n) (c := G.lbMap c hc) h)
    exact (ghat_of_not _ _ h2).trans (ghat_of_not _ _ h1).symm
  obtain ⟨z, hz, hcz, hcz'⟩ := G.lbond_lbOf c hc hsc
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by rw [hz]; exact hc
  have hze : upN (hS G.T) G.T.mT G.T.k G.n (ofs z (Pi.single c.1.2.2 1)) ∈ G.X :=
    hX z hz _ fun i => (abs_single_le_one c.1.2.2 i (c := 1) (by simp)).trans (by push_cast; omega)
  have hbc := G.bO_corr hzX c.1.2.2 hze
  by_cases hb : (c.1.2.2, z) ∈ bO G.S G.n
  swap
  · -- the bond `(μ, z)` lies outside `𝖻(𝒪)`, and so does `(μ, τₙz)`
    have hb' : (G.τ.σ c.1.2.2, G.τn z) ∉ bO G.S' G.n := fun h => hb (hbc.1 h)
    have h1 : ¬ RetainedUnit.FromBO G.S G.n c := fun h =>
      hb ((fromBO_iff (S := G.S) (n := G.n) (c := c) (b := (c.1.2.2, z)) hcz).1 h)
    have h2 : ¬ RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) := fun h =>
      hb' ((fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap c hc) (b := (G.τ.σ c.1.2.2, G.τn z)) hcz').1 h)
    exact (ghat_of_not _ _ h2).trans (ghat_of_not _ _ h1).symm
  have hb' := hbc.2 hb
  have hcz0 : WalkFamilies.lbOf G.hn (c.1.2.2, z) hb = c := Subtype.ext hcz
  have hmap : G.lbMap c hc = WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) (hb') := by
    have := G.lbMap_lbOf hzX c.1.2.2 hb hb' (G.initialFine_lbOf_mem hzX c.1.2.2 hb)
    rw [← this]
    congr 1
    exact hcz0.symm
  have h1 : ∀ g : LBond (oldSeq G.S' G.n) → Matrix (Fin N) (Fin N) ℂ,
      WalkFamilies.ghat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) g
        (WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) (hb')) =
      WalkFamilies.g2op G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n)
        (WalkFamilies.formOfDataL G.S' G.n (bO G.S' G.n) g) (G.τ.σ c.1.2.2) (G.τn z) := fun g =>
    WalkFamilies.liftFL_lbOf G.hn' (hb') _
  have h2 : ∀ g : LBond (oldSeq G.S G.n) → Matrix (Fin N) (Fin N) ℂ,
      WalkFamilies.ghat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) g
        (WalkFamilies.lbOf G.hn (c.1.2.2, z) (hb)) =
      WalkFamilies.g2op G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n)
        (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) g) c.1.2.2 z := fun g =>
    WalkFamilies.liftFL_lbOf G.hn (hb) _
  rw [hmap, h1 (G.transportD f)]
  calc _ = WalkFamilies.g2op G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n)
        (WalkFamilies.formOfDataL G.S G.n (bO G.S G.n) f) c.1.2.2 z := by
        rw [← hz] at hA
        exact G.g2op_tr z R hR (fun v hv => hX z hz v fun i => (hv i).trans (by push_cast; omega))
          (fun v hv => hsm v fun i => (hv i).trans (by push_cast; omega)) (hO2 z hz) hA hnn hnn' _ _
          (G.formOfData_corr f R (hX z hz) hsm) (hg.imp id fun hg => hg z hz) c.1.2.2
    _ = WalkFamilies.ghat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f
        (WalkFamilies.lbOf G.hn (c.1.2.2, z) (hb)) := (h2 f).symm
    _ = _ := congrArg (WalkFamilies.ghat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) f) hcz0

end WGrid

end GridMaps
end CoreLean
