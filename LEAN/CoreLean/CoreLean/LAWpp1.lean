module

public import CoreLean.RetainedAdmissiblePrincipalLog
public import CoreLean.RetainedLandauBoxAverages
public import CoreLean.GridDG16
public import CoreLean.LADirFixed

@[expose] public section

/-! # The site factors of the admissible transformation on boxes of two sequences

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the principal admissible transformation `w''` of
a cube chart (`principalAdmissibleTransformation`) is formed from the accumulated site factors of the canonical
averages (`admissibleFactorDataWith`), which are local: the normalised configuration of the level `j + 1` is the
relative average of that of the level `j`, gauged by the inverse of the one-step site factor, and the site factor at a
coarse site is the exponential of the mean logarithm of the transports of the block of that site
(`admissibleStepFactorWith`). At the trivial base the reference transports are `id` (`averaged_oneC`, `trans_oneC`).
For two sequences `S`, `S'` with `L' = L`, and configurations `W`, `W'` which agree on the fine boxes of the radius
`fdRad_j(R)` about the fine sites of coarse sites `y`, `y'` of the level `j`:
* `expMeanLogWith_agree₂`: the mean logarithms over the blocks agree when the arguments agree (the blocks of `S` and
  `S'` are the same up to the equality `h' = h`);
* `factorDataWith_agree₂`: the normalised configurations agree on the coarse boxes of the radius `R` about `y`, `y'`,
  and the accumulated site factors agree at the sites of these boxes (`Mcfg_agree₂`, `trans_agree₂`, `up_ofs`).
* `fdRad`, `sum_pts_cast`, `expMeanLogWith_agree₂`, `stepFactorWith_oneC`, `factorDataWith_agree₂`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths MultiscaleAverages SequenceAverages Blocks RetainedUnit LevelsBridge RelativeAverage
  AxialStraightLattice BlockPaths RetainedGauge

variable {N : ℕ}

/-- **The radius on the fine lattice which carries the radius `R` of the site factors on the level `j`.** -/
def fdRad (hh : ℕ) : ℕ → ℕ → ℕ
  | 0, R => R
  | j + 1, R => fdRad hh j ((2 * hh + 1) * (R + 1) + 7 * hh + 3)

/-- Sums over the points of two equal block sizes agree when the summands agree through the cast. -/
lemma sum_pts_cast {M : Type*} [AddCommMonoid M] {h h' : ℕ} (hhh : h' = h) (F : Pts h → M) (F' : Pts h' → M)
    (hF : ∀ x' : Pts h', F' x' = F (cast (congrArg Pts hhh) x')) : ∑ x', F' x' = ∑ x, F x := by
  subst hhh
  exact Finset.sum_congr rfl fun x _ => hF x

/-- **The mean logarithms over the blocks of two sequences with `L' = L` agree** when the arguments agree. -/
lemma expMeanLogWith_agree₂ (S S' : SeqDom) (hL : S'.L = S.L)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (F : Pts (hS S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (F' : Pts (hS S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hhh : hS S' = hS S) (hF : ∀ x' : Pts (hS S'), F' x' = F (cast (congrArg Pts hhh) x')) :
    expMeanLogWith S' log F' = expMeanLogWith S log F := by
  unfold expMeanLogWith
  have hsum : ∑ x', log (F' x') = ∑ x, log (F x) :=
    sum_pts_cast hhh (fun x => log (F x)) (fun x' => log (F' x')) fun x' => by rw [hF]
  rw [hsum, hL]

/-- **The one-step site factor at the trivial base**: the reference transports are `id`. -/
lemma stepFactorWith_oneC (S : SeqDom) (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (j : ℕ)
    (V : Config N (nn (hS S) S.mT S.k j)) (y : Site (nn (hS S) S.mT S.k (j + 1))) :
    admissibleStepFactorWith S .mean log (oneC : Config N (SequenceAverages.N0 S)) j V y =
      expMeanLogWith S log (fun x => trans V (up (hS S) S.mT S.k j y) (hS S) x) := by
  show expMeanLogWith S log (fun x => blockTransport .mean V (up (hS S) S.mT S.k j y) (hS S) x *
      (blockTransport .mean (averaged S (oneC : Config N (SequenceAverages.N0 S)) j) (up (hS S) S.mT S.k j y)
        (hS S) x)⁻¹) = _
  congr 1
  funext x
  show trans V _ (hS S) x * (trans (averaged S (oneC : Config N (SequenceAverages.N0 S)) j) _ (hS S) x)⁻¹ = _
  rw [averaged_oneC, trans_oneC, _root_.inv_one, mul_one]

/-- **The site factors of the admissible transformation agree on corresponding boxes** (see the module
documentation). -/
theorem factorDataWith_agree₂ (S S' : SeqDom) (hL : S'.L = S.L)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (W : Config N (SequenceAverages.N0 S)) (W' : Config N (SequenceAverages.N0 S')) :
    ∀ j, j ≤ S.k → j ≤ S'.k → ∀ (y : Site (nn (hS S) S.mT S.k j)) (y' : Site (nn (hS S') S'.mT S'.k j)) (R : ℕ),
      AgreeOn W W' (upN (hS S) S.mT S.k j y) (upN (hS S') S'.mT S'.k j y') (fdRad (hS S) j R) →
      AgreeOn (admissibleFactorDataWith S .mean log oneC W j).1 (admissibleFactorDataWith S' .mean log oneC W' j).1
          y y' R ∧
        ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) →
          (admissibleFactorDataWith S' .mean log oneC W' j).2 (ofs y' v) =
            (admissibleFactorDataWith S .mean log oneC W j).2 (ofs y v) := by
  have hhh : hS S' = hS S := by unfold hS; rw [hL]
  have hLz : Lz (hS S') = Lz (hS S) := by rw [hhh]
  intro j
  induction j with
  | zero =>
    intro _ _ y y' R hA
    exact ⟨hA, fun v _ => rfl⟩
  | succ j ih =>
    intro hj hj' y y' R hA
    set R₁ := (2 * (hS S) + 1) * (R + 1) + 7 * (hS S) + 3 with hR₁
    obtain ⟨hV, hF⟩ := ih (by omega) (by omega) (up (hS S) S.mT S.k j y) (up (hS S') S'.mT S'.k j y') R₁ hA
    have hjk : j < S.k := by omega
    have hjk' : j < S'.k := by omega
    have hh0 : (0 : ℤ) ≤ ((hS S) : ℤ) := Int.natCast_nonneg _
    have hLzv : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ)) → ∀ i,
        |Lz (hS S) * v i| ≤ (2 * ((hS S) : ℤ) + 1) * ((R + 1 : ℕ) : ℤ) := fun v hv i => by
      have hL0 : (0 : ℤ) ≤ Lz (hS S) := by unfold Lz; omega
      rw [abs_mul, abs_of_nonneg hL0]
      have := mul_le_mul_of_nonneg_left (hv i) hL0
      unfold Lz at this ⊢
      exact this
    -- the one-step site factors agree at the sites of the box of the radius `R + 1`
    have hstep : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ)) →
        admissibleStepFactorWith S' .mean log oneC j (admissibleFactorDataWith S' .mean log oneC W' j).1
            (ofs y' v) =
          admissibleStepFactorWith S .mean log oneC j (admissibleFactorDataWith S .mean log oneC W j).1
            (ofs y v) := by
      intro v hv
      rw [stepFactorWith_oneC, stepFactorWith_oneC]
      refine expMeanLogWith_agree₂ S S' hL log _ _ hhh fun x' => ?_
      rw [up_ofs (hS S') S'.mT S'.k j hjk', up_ofs (hS S) S.mT S.k j hjk, hLz]
      have hsh := hV.shift (fun σ => Lz (hS S) * v σ) (4 * (hS S) + 1) fun i => by
        have h1 := hLzv v hv i
        have h2 : ((4 * (hS S) + 1 : ℕ) : ℤ) = 4 * ((hS S) : ℤ) + 1 := by push_cast; ring
        have h3 : ((R₁ : ℕ) : ℤ) = (2 * ((hS S) : ℤ) + 1) * ((R + 1 : ℕ) : ℤ) + 7 * ((hS S) : ℤ) + 3 := by
          rw [hR₁]; push_cast; ring
        rw [h2, h3]
        linarith only [h1, hh0]
      exact trans_agree₂ (hS S) (hS S') hhh hsh le_rfl x'
    refine ⟨fun v hv μ => ?_, fun v hv => ?_⟩
    · -- the normalised configurations: the relative averages gauged by the inverse site factors
      have hv1 : ∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ) := fun i => by have := hv i; push_cast; linarith only [this]
      have hv2 : ∀ i, |(v + (Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) i| ≤ ((R + 1 : ℕ) : ℤ) := fun i => by
        rw [Pi.add_apply]
        have h1 := abs_add_le (v i) ((Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i)
        have h2 : |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := by
          by_cases hi : i = μ
          · subst hi; simp
          · rw [Pi.single_eq_of_ne hi]; simp
        have := hv i
        push_cast
        linarith only [h1, h2, this]
      have hM := Mcfg_agree₂ (hS S) (hS S') hhh (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) hjk hjk' hV
        (R' := R) (by rw [hR₁, mul_add, mul_one]; generalize (2 * (hS S) + 1) * R = P; omega) v hv μ
      have e1 : ofs y v + unit _ μ = ofs y (v + (Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) := by rw [ofs_add_single, one_smul]
      have e1' : ofs y' v + unit _ μ = ofs y' (v + (Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) := by rw [ofs_add_single, one_smul]
      have eA : ∀ w : Site (nn (hS S) S.mT S.k (j + 1)),
          (admissibleFactorDataWith S .mean log oneC W (j + 1)).1 μ w =
            (admissibleStepFactorWith S .mean log oneC j (admissibleFactorDataWith S .mean log oneC W j).1 w)⁻¹ *
              Mcfg (hS S) S.mT S.k (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) j
                (admissibleFactorDataWith S .mean log oneC W j).1 μ w *
              ((admissibleStepFactorWith S .mean log oneC j (admissibleFactorDataWith S .mean log oneC W j).1
                (w + unit _ μ))⁻¹)⁻¹ := fun w => rfl
      have eA' : ∀ w : Site (nn (hS S') S'.mT S'.k (j + 1)),
          (admissibleFactorDataWith S' .mean log oneC W' (j + 1)).1 μ w =
            (admissibleStepFactorWith S' .mean log oneC j (admissibleFactorDataWith S' .mean log oneC W' j).1 w)⁻¹ *
              Mcfg (hS S') S'.mT S'.k (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) j
                (admissibleFactorDataWith S' .mean log oneC W' j).1 μ w *
              ((admissibleStepFactorWith S' .mean log oneC j (admissibleFactorDataWith S' .mean log oneC W' j).1
                (w + unit _ μ))⁻¹)⁻¹ := fun w => rfl
      rw [eA, eA']
      rw [e1, e1', hstep v hv1, hstep _ hv2, hM]
    · -- the accumulated site factors
      have hv1 : ∀ i, |v i| ≤ ((R + 1 : ℕ) : ℤ) := fun i => by have := hv i; push_cast; linarith only [this]
      have eB : ∀ w : Site (nn (hS S) S.mT S.k (j + 1)),
          (admissibleFactorDataWith S .mean log oneC W (j + 1)).2 w =
            (admissibleFactorDataWith S .mean log oneC W j).2 (up (hS S) S.mT S.k j w) *
              admissibleStepFactorWith S .mean log oneC j (admissibleFactorDataWith S .mean log oneC W j).1 w :=
        fun w => rfl
      have eB' : ∀ w : Site (nn (hS S') S'.mT S'.k (j + 1)),
          (admissibleFactorDataWith S' .mean log oneC W' (j + 1)).2 w =
            (admissibleFactorDataWith S' .mean log oneC W' j).2 (up (hS S') S'.mT S'.k j w) *
              admissibleStepFactorWith S' .mean log oneC j (admissibleFactorDataWith S' .mean log oneC W' j).1 w :=
        fun w => rfl
      rw [eB, eB']
      rw [hstep v hv1, up_ofs (hS S') S'.mT S'.k j hjk', up_ofs (hS S) S.mT S.k j hjk, hLz]
      congr 1
      refine hF _ fun i => ?_
      have h1 := hLzv v hv1 i
      have h3 : ((R₁ : ℕ) : ℤ) = (2 * ((hS S) : ℤ) + 1) * ((R + 1 : ℕ) : ℤ) + 7 * ((hS S) : ℤ) + 3 := by
        rw [hR₁]; push_cast; ring
      rw [h3]
      linarith only [h1, hh0]

end GridMaps
end CoreLean
