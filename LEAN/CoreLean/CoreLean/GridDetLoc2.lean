module

public import CoreLean.DetEntry
public import CoreLean.GridCellsMeet
public import CoreLean.WalkLocality
public import CoreLean.PermAvg
public import CoreLean.GridDetLoc1

@[expose] public section

/-! # The determinant terms under grid maps: the corner values (`cor:determinant-locality`, D3–D4)

The diagonal entry `(K_ι(q)Z1_b)(b)` of a term of a walk family vanishes unless the first end of `b` lies in `X(ω)`, by
(W1) (`diag_zero`). For corresponding indices of `lem:walk-locality` the diagonal entries at `b` and at `τb` agree
(`WGrid.diag_eq`): if the first end of `b` lies in `X₀` this is the transport identity at `Z1_b`, whose transport is
`Z1_{τb}`; otherwise both vanish, the sets `X(ω) ⊂ X₀` and `X(τω) ⊂ τ(X₀)` missing the first ends. At the parameters
`1_σ` the coefficients of corresponding walks agree (`WGrid.cellsP_sub_iff`), the walks with a nonzero coefficient
have `X⁺(ω) ⊂ X`, and so `l'_{τb}(1_{τσ})` at the transported quadruple is `l_b(1_σ)` (`WGrid.lb_corner`). The
admissibility is used only on the sets `X(ω)` of these walks, so the same holds at quadruples admissible on sets `W`, `W'`
which contain them (`WGrid.lb_cornerW`, of which `lb_corner` is the case `W = X`, `W' = τ(X)`). -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages WalkLocal LatticePaths SequenceIndex
  BlockFormDirichlet.LayerBump ParamWalks

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Gen

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

omit [NeZero N] in
/-- The cube `□̃^{r+4}` of the first cube of a walk lies in `X(ω)`. -/
lemma enl_first_sub (ω : RWalk hD RW) : enl ω.first.1 (ω.first.2 + 4) ⊆ ω.X := fun _ hx =>
  Set.mem_iUnion₂.2 ⟨ω.first, ω.first_mem, enl_mono _ (by omega) hx⟩

/-- **(W1) at the diagonal**: the value at `b` of a term of a family of data vanishes unless the first end of `b` lies
in `X(ω)`. -/
lemma diag_zero {Gg : GaugeGroup N} (hRM : S.L ≤ S.R * S.L ^ S.mM) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {C δ : ℝ} {p : ℤ} {I : Type*} {ω : I → RWalk hD RW} {bn : I → ℝ}
    {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily Gg (dataKind S) (dataKind S) 𝔔 C p δ ω bn K) {ι : I} {Φ : Quad S N}
    (hadm : WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ) (f : LBond S → Mat) {b : LBond S} (hb : initialFine S b ∉ (ω ι).X) :
    K ι Φ f b = 0 := by
  have hz := hK.vanishes_first ι Φ hadm f (layerInitialCenter b)
    (by rw [layerInitialCenter_val S hRM]; exact fun h => hb (enl_first_sub _ h))
  have h1 := le_dataKind_blk S Φ.U (K ι Φ f) (c := b) rfl
  rw [hz] at h1
  exact norm_le_zero_iff.1 h1

end Gen

namespace WGrid

variable (G : WGrid)

omit [NeZero N] in
/-- The side of the cells divides the period of the first torus. -/
lemma dvd_N0 {m : ℕ} (hmn : m + G.n ≤ G.T.mT + G.T.k) : G.S.L ^ (m + G.n) ∣ SequenceAverages.N0 G.T := by
  rw [SequenceAverages.N0_eq]
  exact Dvd.dvd.mul_left (pow_dvd_pow _ hmn) _

omit [NeZero N] in
/-- The side of the cells divides the period of the second torus. -/
lemma dvd_N0' {m : ℕ} (hmn' : m + G.n ≤ G.T'.mT + G.T'.k) : G.S.L ^ (m + G.n) ∣ SequenceAverages.N0 G.T' := by
  rw [SequenceAverages.N0_eq, show G.T'.L = G.S.L from G.hL]
  exact Dvd.dvd.mul_left (pow_dvd_pow _ hmn') _

omit [NeZero N] in
/-- A walk whose sites within `a_n` lie in `X` lies in `X₀`. -/
lemma X_sub_inner {RW : ℕ} {ω : RWalk G.hD RW} (h : xplusF (G.S.L ^ G.n) ω.X ⊆ G.X) : ω.X ⊆ G.inner :=
  (xplus_sub_iff _ _ _).1 h

/-- **The diagonal entries of corresponding terms agree.** -/
theorem diag_eq {Gg : GaugeGroup N} {RW : ℕ} {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} {C C' δ δ' : ℝ} {p p' : ℤ} {I I' : Type*}
    {ω : I → RWalk G.hD RW} {bn : I → ℝ} {K : I → Quad G.T N → (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)}
    {ω' : I' → RWalk G.hD' RW} {bn' : I' → ℝ}
    {K' : I' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)}
    (hK : IsWalkFamily Gg (dataKind G.T) (dataKind G.T) 𝔔 C p δ ω bn K)
    (hK' : IsWalkFamily Gg (dataKind G.T') (dataKind G.T') 𝔔' C' p' δ' ω' bn' K')
    (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {ι : I} {ι' : I'}
    (hdom : xplusF (G.S.L ^ G.n) (ω ι).X ⊆ G.X) (hdom' : xplusF (G.S.L ^ G.n) (ω' ι').X ⊆ G.τ.map '' G.X)
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hadm : WalkFamilies.Admissible G.hD RW 𝔔 (ω ι).X Φ)
    (hadm' : WalkFamilies.Admissible G.hD' RW 𝔔' (ω' ι').X Φ')
    (hT : ∀ f, K' ι' Φ' (G.inn.transportD f) = G.inn.transportD (K ι Φ f))
    (b : LBond G.T) (hb : initialFine G.T b ∈ G.X) (Z : Mat) :
    K' ι' Φ' (Pi.single (M := fun _ => Mat) (G.lbMap b hb) Z) (G.lbMap b hb) =
      K ι Φ (Pi.single (M := fun _ => Mat) b Z) b := by
  by_cases hin : initialFine G.T b ∈ G.inner
  · have h1 := G.inn.transportD_single b hin Z
    have h2 := hT (Pi.single (M := fun _ => Mat) b Z)
    rw [h1] at h2
    exact (congrFun h2 (G.inn.lbMap b hin)).trans (G.inn.transportD_map _ b hin)
  · have h0 : K ι Φ (Pi.single (M := fun _ => Mat) b Z) b = 0 :=
      diag_zero hRM hK hadm _ fun h => hin (G.X_sub_inner hdom h)
    rw [h0]
    have hXi' : (ω' ι').X ⊆ G.τ.map '' G.inner := by
      rw [G.image_inner]
      exact (xplus_sub_iff _ _ _).1 hdom'
    refine diag_zero hRM' hK' hadm' _ fun h => hin ?_
    rw [G.initialFine_lbMap] at h
    obtain ⟨x, hx, hxe⟩ := hXi' h
    rwa [← G.τ.injOn (G.inner_sub hx) hb hxe]

end WGrid

namespace WGrid

variable (G : WGrid)

omit [NeZero N] in
/-- The centre of a cell of a polymer lies in `X`. -/
lemma crd_mem {m : ℕ} {X : Finset (Tor (ellT G.T.L G.T.mT))}
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c) {c : Tor (ellT G.T.L G.T.mT)} (hc : c ∈ X) :
    crd G.T 0 c ∈ G.X := by
  rw [hXX]
  refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
  show G.T.ef (crd G.T 0 c) ∈ cell _ c
  rw [latPt_spec G.T (hXL c hc), mem_cell, sub_self, norm_zero]
  exact (div_pos (piSide_pos m G.n) two_pos).le

/-- **The corner values of the determinant terms agree** (`cor:determinant-locality`, D3–D4), at quadruples admissible
on sets `W`, `W'` which contain `X(ω)` for every walk with `X⁺(ω)` in the cells of `X`, respectively of `τ(X)` (such as
the core's `X⁻`): for a bond `b` whose cell lies in the polymer `X` and a set `σ` of cells of `X`, `l'_{τb}(1_{τσ})` at
a quadruple which agrees with the transport of `Φ` on `τ(X)` equals `l_b(1_σ)` at `Φ`. -/
theorem lb_cornerW {Gg : GaugeGroup N} (hG : Gg.LieInput) {RW m : ℕ} (hmn : m + G.n ≤ G.T.mT + G.T.k)
    (hmn' : m + G.n ≤ G.T'.mT + G.T'.k) (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (h4L : 4 < G.T.L) (hMw : (20 + 2 * RW) * G.T.L * G.T.L ^ G.T.mM ≤ G.T.L ^ m) (hn : G.T.Ω (G.n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * G.T.L) ≤ G.T.R) (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (h4L' : 4 < G.T'.L) (hMw' : (20 + 2 * RW) * G.T'.L * G.T'.L ^ G.T'.mM ≤ G.T'.L ^ m) (hn' : G.T'.Ω (G.n + 1) = ∅)
    (hsep' : 27 * ((20 + 2 * RW) * G.T'.L) ≤ G.T'.R) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} {C C' δ δ' : ℝ} {I I' : Type}
    {ω : I → RWalk G.hD RW} {bn : I → ℝ} {K : I → Quad G.T N → (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)}
    {ω' : I' → RWalk G.hD' RW} {bn' : I' → ℝ}
    {K' : I' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)}
    (hK : IsWalkFamily Gg (dataKind G.T) (dataKind G.T) 𝔔 C 0 δ ω bn K)
    (hK' : IsWalkFamily Gg (dataKind G.T') (dataKind G.T') 𝔔' C' 0 δ' ω' bn' K') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hloc : G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' ω K ω' K')
    (X : Finset (Tor (ellT G.T.L G.T.mT)))
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c)
    (hN : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T) (hN' : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T')
    (hsm : ∀ ι, (ω ι).X ⊆ G.X → ∀ q ∈ (ω ι).cubes, 2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T : ℝ) ∧
      2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T' : ℝ))
    (b : LBond G.T) (hkb : kb m G.n b ∈ X) (hb : initialFine G.T b ∈ G.X) (σ : Finset (Pb hmn b))
    (hσ : ∀ p ∈ σ, p.1 ∈ X) (σ' : Finset (Pb hmn' (G.lbMap b hb)))
    (hσ' : (↑(σ'.map ⟨Subtype.val, Subtype.val_injective⟩) : Set (Tor (ellT G.T'.L G.T'.mT))) =
      G.cellMap '' ↑(σ.map ⟨Subtype.val, Subtype.val_injective⟩))
    {W : Set (Site (SequenceAverages.N0 G.T))}
    (hW : ∀ ω₁ : RWalk G.hD RW, Xplus G.n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c → ω₁.X ⊆ W)
    {W' : Set (Site (SequenceAverages.N0 G.T'))}
    (hW' : ∀ ω₁ : RWalk G.hD' RW, Xplus G.n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := G.T') m G.n) (G.cellMap c) →
      ω₁.X ⊆ W')
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 W Φ)
    (hΦ' : WalkFamilies.Admissible G.hD' RW 𝔔' W' Φ')
    (hE : G.τ.QuadCorr W Φ Φ') :
    lb hG hmn' ω' K' (G.lbMap b hb) (extP hmn' (G.lbMap b hb) (restrP σ' fun _ => 1)) Φ' =
      lb hG hmn ω K b (extP hmn b (restrP σ fun _ => 1)) Φ := by
  obtain ⟨e, he⟩ := hloc
  have hdN := G.dvd_N0 hmn
  have hdN' := G.dvd_N0' hmn'
  have hkX : crd G.T 0 (kb m G.n b) ∈ G.X := G.crd_mem hXL hXX hkb
  have hkb' : kb (S := G.T') m G.n (G.lbMap b hb) = G.cellMap (kb m G.n b) := G.kb_lbMap hmn' hv hdN hdN' b hb hkX
  have hIm := G.image_cells X hXL hXX hN hN'
  -- the sets `Y` and `Y'` of the cells of `X` and of their images
  obtain ⟨Y, hY_def⟩ : ∃ Y : Set (Tor (ellT G.T.L G.T.mT)), Y = ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c :=
    ⟨_, rfl⟩
  obtain ⟨Y', hY'_def⟩ : ∃ Y' : Set (Tor (ellT G.T'.L G.T'.mT)),
      Y' = ⋃ c ∈ X, cell (piSide (S := G.T') m G.n) (G.cellMap c) := ⟨_, rfl⟩
  have hYsig : Ysig hmn b σ ⊆ Y := by
    rw [hY_def]
    rintro y (hy | hy)
    · exact Set.mem_iUnion₂.2 ⟨_, hkb, hy⟩
    · obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.1 hy
      exact Set.mem_iUnion₂.2 ⟨_, hσ p hp, hyp⟩
  have hYsig' : Ysig hmn' (G.lbMap b hb) σ' ⊆ Y' := by
    rw [hY'_def]
    rintro y (hy | hy)
    · rw [hkb'] at hy
      exact Set.mem_iUnion₂.2 ⟨_, hkb, hy⟩
    · obtain ⟨p', hp', hyp⟩ := Set.mem_iUnion₂.1 hy
      have hm : p'.1 ∈ (↑(σ'.map ⟨Subtype.val, Subtype.val_injective⟩) : Set (Tor (ellT G.T'.L G.T'.mT))) :=
        Finset.mem_map.2 ⟨p', hp', rfl⟩
      rw [hσ'] at hm
      obtain ⟨c, hc, hce⟩ := hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hc
      rw [← hce] at hyp
      exact Set.mem_iUnion₂.2 ⟨_, hσ p hp, hyp⟩
  have hXY : G.T.ef ⁻¹' Y = G.X := by rw [hY_def]; exact hXX.symm
  have hXY' : G.T'.ef ⁻¹' Y' = G.τ.map '' G.X := by rw [hY'_def]; exact hIm.symm
  -- the coefficients
  obtain ⟨cf, hcf⟩ : ∃ cf : I → ℂ, cf = fun ι =>
      cellParam (cellsP hmn (cell (piSide (S := G.T) m G.n) (kb m G.n b))) (extP hmn b (restrP σ fun _ => 1)) (ω ι) :=
    ⟨_, rfl⟩
  obtain ⟨cf', hcf'⟩ : ∃ cf' : I' → ℂ, cf' = fun ι' =>
      cellParam (cellsP hmn' (cell (piSide (S := G.T') m G.n) (kb m G.n (G.lbMap b hb))))
        (extP hmn' (G.lbMap b hb) (restrP σ' fun _ => 1)) (ω' ι') := ⟨_, rfl⟩
  have hadm : ∀ ι, cf ι ≠ 0 → WalkFamilies.Admissible G.hD RW 𝔔 (ω ι).X Φ := fun ι h => by
    exact hΦ.mono (X_sub_Ysig_W hmn b σ _ (ω ι) (by rw [hcf] at h; exact h) (hYsig.trans hY_def.subset) hW)
  have hadm' : ∀ ι', cf' ι' ≠ 0 → WalkFamilies.Admissible G.hD' RW 𝔔' (ω' ι').X Φ' := fun ι' h => by
    exact hΦ'.mono (X_sub_Ysig_W hmn' (G.lbMap b hb) σ' _ (ω' ι') (by rw [hcf'] at h; exact h)
      (hYsig'.trans hY'_def.subset) hW')
  have hdom : ∀ ι, cf ι ≠ 0 → xplusF (G.S.L ^ G.n) (ω ι).X ⊆ G.X := fun ι h => by
    rw [← hXY]
    exact (xplusF_sub_Xplus G.n (ω ι)).trans
      (Set.preimage_mono ((Xplus_sub_Ysig hmn b σ _ (ω ι) (by rw [hcf] at h; exact h)).trans hYsig))
  have hdom' : ∀ ι', cf' ι' ≠ 0 → xplusF (G.S.L ^ G.n) (ω' ι').X ⊆ G.τ.map '' G.X := fun ι' h => by
    rw [← hXY']
    have h1 := (xplusF_sub_Xplus G.n (ω' ι')).trans
      (Set.preimage_mono ((Xplus_sub_Ysig hmn' (G.lbMap b hb) σ' _ (ω' ι') (by rw [hcf'] at h; exact h)).trans hYsig'))
    have eL : G.T'.L ^ G.n = G.S.L ^ G.n := by rw [show G.T'.L = G.S.L from G.hL]
    rwa [eL] at h1
  -- summability
  have hsum : ∀ f, Summable fun ι => cf ι • K ι Φ f := by
    have dk := dataKind_isBlockNorm (N := N) G.T hRM
    have dks := dataKind_isSeminormKind (N := N) (S := G.T)
    have hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * 0) * Real.exp (δ / 2 * (ω ι).dist y y') := fun ι y y' =>
      hcf ▸ coef_bound hmn h4L hMw hn b σ _ le_rfl hδ (by simp; positivity) (fun _ => by simp) (ω ι) y y'
    exact (cparam_block_bound_on hsep hK dk dk dks dks hδ hpw hadm (X := Set.univ)
      (fun _ _ => Set.subset_univ _) (fun _ _ => Set.subset_univ _)).1
  have hsum' : ∀ f, Summable fun ι' => cf' ι' • K' ι' Φ' f := by
    have dk := dataKind_isBlockNorm (N := N) G.T' hRM'
    have dks := dataKind_isSeminormKind (N := N) (S := G.T')
    have hpw : ∀ ι' y y', ‖cf' ι'‖ ≤ Real.exp (16 * 0) * Real.exp (δ' / 2 * (ω' ι').dist y y') := fun ι' y y' =>
      hcf' ▸ coef_bound hmn' h4L' hMw' hn' (G.lbMap b hb) σ' _ le_rfl hδ' (by simp; positivity) (fun _ => by simp)
        (ω' ι') y y'
    exact (cparam_block_bound_on hsep' hK' dk dk dks dks hδ' hpw hadm' (X := Set.univ)
      (fun _ _ => Set.subset_univ _) (fun _ _ => Set.subset_univ _)).1
  -- corresponding coefficients agree
  have hA : ∀ c ∈ (↑(σ.map ⟨Subtype.val, Subtype.val_injective⟩) : Set (Tor (ellT G.T.L G.T.mT))),
      c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n) ∧ crd G.T 0 c ∈ G.X := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hc
    exact ⟨hXL _ (hσ p hp), G.crd_mem hXL hXX (hσ p hp)⟩
  have hcfe : ∀ x : {ι : I // xplusF (G.S.L ^ G.n) (ω ι).X ⊆ G.X}, cf' (e x).1 = cf x.1 := fun x => by
    have hW := (he x).1
    have hX : (ω x.1).X ⊆ G.X := (G.X_sub_inner x.2).trans G.inner_sub
    have hiff := G.cellsP_sub_iff hW hX hmn hmn' hv hdN hdN' (kb_spec (S := G.T) m G.n b).1 hkX (hsm x.1 hX) _ hA
    rw [← hσ', ← hkb'] at hiff
    rw [hcf, hcf']
    simp only [cellParam_restr_one, hiff]
  -- the sums over the indices whose sets `X⁺` lie in `X`
  have key : ∀ Z : Mat, Lfun hmn' ω' K' (G.lbMap b hb) (extP hmn' (G.lbMap b hb) (restrP σ' fun _ => 1)) Φ'
      (Pi.single (M := fun _ => Mat) (G.lbMap b hb) Z) (G.lbMap b hb) =
      Lfun hmn ω K b (extP hmn b (restrP σ fun _ => 1)) Φ (Pi.single (M := fun _ => Mat) b Z) b := by
    intro Z
    have e1 : Lfun hmn' ω' K' (G.lbMap b hb) (extP hmn' (G.lbMap b hb) (restrP σ' fun _ => 1)) Φ'
        (Pi.single (M := fun _ => Mat) (G.lbMap b hb) Z) =
        ∑' ι', cf' ι' • K' ι' Φ' (Pi.single (M := fun _ => Mat) (G.lbMap b hb) Z) := by rw [hcf']; rfl
    have e2 : Lfun hmn ω K b (extP hmn b (restrP σ fun _ => 1)) Φ (Pi.single (M := fun _ => Mat) b Z) =
        ∑' ι, cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b Z) := by rw [hcf]; rfl
    rw [e1, e2]
    rw [Pi.tsum_apply (hsum' (Pi.single (M := fun _ => Mat) (G.lbMap b hb) Z)),
      Pi.tsum_apply (hsum (Pi.single (M := fun _ => Mat) b Z))]
    simp only [Pi.smul_apply]
    have hs : Function.support (fun ι => cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b Z) b) ⊆
        {ι | xplusF (G.S.L ^ G.n) (ω ι).X ⊆ G.X} := fun ι h => hdom ι (left_ne_zero_of_smul h)
    have hs' : Function.support (fun ι' => cf' ι' • K' ι' Φ' (Pi.single (M := fun _ => Mat) (G.lbMap b hb) Z) (G.lbMap b hb)) ⊆
        {ι' | xplusF (G.S.L ^ G.n) (ω' ι').X ⊆ G.τ.map '' G.X} := fun ι' h => hdom' ι' (left_ne_zero_of_smul h)
    rw [← tsum_subtype_eq_of_support_subset hs, ← tsum_subtype_eq_of_support_subset hs']
    refine ((Equiv.tsum_eq e (fun x' => cf' x'.1 • K' x'.1 Φ' (Pi.single (M := fun _ => Mat) (G.lbMap b hb) Z)
      (G.lbMap b hb))).symm).trans (tsum_congr fun x => ?_)
    show cf' (e x).1 • K' (e x).1 Φ' (Pi.single (M := fun _ => Mat) (G.lbMap b hb) Z) (G.lbMap b hb) =
      cf x.1 • K x.1 Φ (Pi.single (M := fun _ => Mat) b Z) b
    rw [hcfe x]
    by_cases h0 : cf x.1 = 0
    · rw [h0, zero_smul, zero_smul]
    · have ha := hadm x.1 h0
      have hEq : G.τ.QuadCorr (ω x.1).X Φ Φ' := by
        have hX : (ω x.1).X ⊆ G.X := (G.X_sub_inner x.2).trans G.inner_sub
        exact hE.mono (X_sub_Ysig_W hmn b σ _ (ω x.1) (by rw [hcf] at h0; exact h0) (hYsig.trans hY_def.subset) hW) hX
      have ha' := ((he x).2 Φ Φ' hEq).1.1 ha
      have hT := ((he x).2 Φ Φ' hEq).2 ha
      rw [G.diag_eq hK hK' hRM hRM' x.2 (e x).2 ha ha' hT b hb Z]
  unfold lb
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key]


/-- **The corner values of the determinant terms agree** (`cor:determinant-locality`, D3–D4): for a bond `b` whose cell
lies in the polymer `X` and a set `σ` of cells of `X`, `l'_{τb}(1_{τσ})` at a quadruple which agrees with the transport
of `Φ` on `τ(X)` equals `l_b(1_σ)` at `Φ`. -/
theorem lb_corner {Gg : GaugeGroup N} (hG : Gg.LieInput) {RW m : ℕ} (hmn : m + G.n ≤ G.T.mT + G.T.k)
    (hmn' : m + G.n ≤ G.T'.mT + G.T'.k) (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (h4L : 4 < G.T.L) (hMw : (20 + 2 * RW) * G.T.L * G.T.L ^ G.T.mM ≤ G.T.L ^ m) (hn : G.T.Ω (G.n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * G.T.L) ≤ G.T.R) (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (h4L' : 4 < G.T'.L) (hMw' : (20 + 2 * RW) * G.T'.L * G.T'.L ^ G.T'.mM ≤ G.T'.L ^ m) (hn' : G.T'.Ω (G.n + 1) = ∅)
    (hsep' : 27 * ((20 + 2 * RW) * G.T'.L) ≤ G.T'.R) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} {C C' δ δ' : ℝ} {I I' : Type}
    {ω : I → RWalk G.hD RW} {bn : I → ℝ} {K : I → Quad G.T N → (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)}
    {ω' : I' → RWalk G.hD' RW} {bn' : I' → ℝ}
    {K' : I' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)}
    (hK : IsWalkFamily Gg (dataKind G.T) (dataKind G.T) 𝔔 C 0 δ ω bn K)
    (hK' : IsWalkFamily Gg (dataKind G.T') (dataKind G.T') 𝔔' C' 0 δ' ω' bn' K') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hloc : G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' ω K ω' K')
    (X : Finset (Tor (ellT G.T.L G.T.mT)))
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c)
    (hN : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T) (hN' : G.S.L ^ (m + G.n) < SequenceAverages.N0 G.T')
    (hsm : ∀ ι, (ω ι).X ⊆ G.X → ∀ q ∈ (ω ι).cubes, 2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T : ℝ) ∧
      2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k G.n +
        piSide (S := G.T) m G.n / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T' : ℝ))
    (b : LBond G.T) (hkb : kb m G.n b ∈ X) (hb : initialFine G.T b ∈ G.X) (σ : Finset (Pb hmn b))
    (hσ : ∀ p ∈ σ, p.1 ∈ X) (σ' : Finset (Pb hmn' (G.lbMap b hb)))
    (hσ' : (↑(σ'.map ⟨Subtype.val, Subtype.val_injective⟩) : Set (Tor (ellT G.T'.L G.T'.mT))) =
      G.cellMap '' ↑(σ.map ⟨Subtype.val, Subtype.val_injective⟩))
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 G.X Φ)
    (hΦ' : WalkFamilies.Admissible G.hD' RW 𝔔' (G.τ.map '' G.X) Φ')
    (hE : G.τ.QuadCorr G.X Φ Φ') :
    lb hG hmn' ω' K' (G.lbMap b hb) (extP hmn' (G.lbMap b hb) (restrP σ' fun _ => 1)) Φ' =
      lb hG hmn ω K b (extP hmn b (restrP σ fun _ => 1)) Φ := by
  have hIm := G.image_cells X hXL hXX hN hN'
  refine G.lb_cornerW hG hmn hmn' hv h4L hMw hn hsep hRM h4L' hMw' hn' hsep' hRM' hK hK' hδ hδ' hloc X hXL hXX hN hN'
    hsm b hkb hb σ hσ σ' hσ' (fun ω₁ h => ?_) (fun ω₁ h => ?_) hΦ hΦ' hE
  · have h1 := X_sub_Yminus (S := G.T) h
    rwa [Yminus_eq, ← hXX] at h1
  · have h1 := X_sub_Yminus (S := G.T') h
    rwa [Yminus_eq, ← hIm] at h1
end WGrid

end GridMaps
end CoreLean
