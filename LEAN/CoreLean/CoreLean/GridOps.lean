module

public import CoreLean.GridHol
public import CoreLean.WalkAgree

@[expose] public section

/-! # The operator `Δ'_𝖺(𝐔)` at matching sites of two tori

`Δ'_𝖺(𝐔) = D^*_𝐔D_𝐔 + Q'^*𝖺Q'` (`SmallFieldDecay.DeltaS_eq`). At a site the first term reads the configuration and the
argument on the unit box around the site (`lap_agree`), and the second the scale of the site, the transports from the
centre of its block and the argument on the block (`Ncon_agree`, through `WalkLocal.Ncon_eq_F`). So the values at
matching sites of two tori agree when these data agree (`DeltaS_agree`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths SmallFieldDecay SmallFieldBlocks SequenceOperators Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma add_unit_eq_ofs {n : ℕ} [NeZero n] (x : Site n) (μ : Fin 4) : x + unit n μ = ofs x (Pi.single μ 1) := by
  have e : (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) = (0 : Fin 4 → ℤ) + Pi.single μ 1 := by simp
  rw [e, ofs_add_single, ofs_zero, one_smul]

lemma sub_unit_eq_ofs {n : ℕ} [NeZero n] (x : Site n) (μ : Fin 4) : x - unit n μ = ofs x (Pi.single μ (-1)) := by
  have e : (Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) = (0 : Fin 4 → ℤ) + Pi.single μ (-1) := by simp
  rw [e, ofs_add_single, ofs_zero, neg_one_smul, sub_eq_add_neg]

lemma abs_single_le_one (μ i : Fin 4) {c : ℤ} (hc : |c| ≤ 1) : |(Pi.single μ c : Fin 4 → ℤ) i| ≤ 1 := by
  by_cases hi : i = μ
  · subst hi; simpa using hc
  · simp [hi]

/-- **The covariant Laplacian at matching sites** reads the configuration and the argument on the unit boxes. -/
lemma lap_agree {n n' : ℕ} [NeZero n] [NeZero n'] (a : ℂ) {U : Config N n} {U' : Config N n'} {x : Site n}
    {x' : Site n'} (hU : AgreeOn U U' x x' 1) {f : Site n → Mat} {f' : Site n' → Mat}
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → f' (ofs x' v) = f (ofs x v)) :
    Ds1 a U' (D0 a U' f') x' = Ds1 a U (D0 a U f) x := by
  unfold Ds1
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h0 : ∀ i, |(0 : Fin 4 → ℤ) i| ≤ 1 := fun i => by simp
  have hp : ∀ i, |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => abs_single_le_one μ i (by simp)
  have hm : ∀ i, |(Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => abs_single_le_one μ i (by simp)
  have hU0 : U' μ x' = U μ x := by have := hU 0 (fun i => by simp) μ; rwa [ofs_zero, ofs_zero] at this
  have hf0 : f' x' = f x := by have := hf 0 h0; rwa [ofs_zero, ofs_zero] at this
  simp only [Dbw, D0, Dfw, Config.val, Bool.false_eq_true, ite_false, sub_add_cancel]
  rw [sub_unit_eq_ofs x μ, sub_unit_eq_ofs x' μ, add_unit_eq_ofs x μ, add_unit_eq_ofs x' μ,
    hU _ (fun i => by have := hm i; omega) μ, hU0, hf0, hf _ hp, hf _ hm]

/-- **The constraint operator at matching sites** reads the scale, the transports from the centre of the block, and
the argument on the block. -/
lemma Ncon_agree {n n' : ℕ} [NeZero n] [NeZero n'] (D : DomSeq n) (D' : DomSeq n') (W : Site n → Site n → GLN)
    (W' : Site n' → Site n' → GLN) (f : Site n → Mat) (f' : Site n' → Mat) (x : Site n) (x' : Site n')
    (hL : D'.L = D.L) (hsc : D'.sc x' = D.sc x)
    (hw : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc x) : ℤ)) →
      W' (bc D' x') (ofs (bc D' x') v) = W (bc D x) (ofs (bc D x) v))
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc x) : ℤ)) → f' (ofs (bc D' x') v) = f (ofs (bc D x) v))
    (hwx : W' (bc D' x') x' = W (bc D x) x) :
    Ncon D' W' f' x' = Ncon D W f x := by
  rw [WalkLocal.Ncon_eq_F, WalkLocal.Ncon_eq_F]
  unfold WalkLocal.NconF
  rw [hL, hsc, hwx]
  congr 3
  refine Finset.sum_congr rfl fun o ho => ?_
  have hh : 2 * half D.L (D.sc x) + 1 = D.L ^ D.sc x := two_half_add_one D.L_odd _
  have hb : ∀ i, |((fun ν => ((o ν : ℤ) - half D.L (D.sc x) : ℤ)) : Fin 4 → ℤ) i| ≤ (half D.L (D.sc x) : ℤ) := by
    intro i
    have := Finset.mem_range.1 (Fintype.mem_piFinset.1 ho i)
    rw [abs_le]
    constructor <;> push_cast <;> omega
  exact (congrArg₂ (fun A B => Ad A B) (hw _ hb) (hf _ hb))

/-- **`Δ'_𝖺(𝐔)` at matching sites of two tori.** -/
theorem DeltaS_agree {n n' : ℕ} [NeZero n] [NeZero n'] (D : DomSeq n) (D' : DomSeq n') (U : Config N n)
    (U' : Config N n') (W : Site n → Site n → GLN) (W' : Site n' → Site n' → GLN) (f : Site n → Mat)
    (f' : Site n' → Mat) (x : Site n) (x' : Site n') (hU : AgreeOn U U' x x' 1)
    (hf1 : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → f' (ofs x' v) = f (ofs x v))
    (hL : D'.L = D.L) (hsc : D'.sc x' = D.sc x)
    (hw : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc x) : ℤ)) →
      W' (bc D' x') (ofs (bc D' x') v) = W (bc D x) (ofs (bc D x) v))
    (hf : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (half D.L (D.sc x) : ℤ)) → f' (ofs (bc D' x') v) = f (ofs (bc D x) v))
    (hwx : W' (bc D' x') x' = W (bc D x) x) :
    DeltaS D' U' W' f' x' = DeltaS D U W f x := by
  have e1 := congrFun (DeltaS_eq D U W f) x
  have e2 := congrFun (DeltaS_eq D' U' W' f') x'
  rw [e1, e2, Pi.add_apply, Pi.add_apply, Ds1L_apply, Ds1L_apply, D0L_apply, D0L_apply,
    lap_agree a1 hU hf1, Ncon_agree D D' W W' f f' x x' hL hsc hw hf hwx]

section Compressed

open CompressedInverse

/-- **Compressed inverses intertwine**: a linear map `J` which commutes with the projections and intertwines the
compressions `ΠTΠ` and `Π'T'Π'` carries the compressed inverse of `T` to that of `T'`. Indeed `u' = J(cinv g)` is in the
range of `Π'` and solves `Π'T'u' = Π'Jg`, whose solution in the range of `Π'` is `cinv' (Jg)`. -/
theorem cinv_intertwine {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {P T : Module.End ℂ V} {P' T' : Module.End ℂ V'} (J : V →ₗ[ℂ] V') (hP : ∀ v, P (P v) = P v)
    (hP' : ∀ v, P' (P' v) = P' v) (hK : IsUnit (ckern P T)) (hK' : IsUnit (ckern P' T'))
    (hJP : ∀ v, J (P v) = P' (J v)) (hJT : ∀ v, P' (T' (J (P v))) = J (P (T (P v)))) (g : V) :
    J (cinv P T g) = cinv P' T' (J g) := by
  set c := cinv P T g with hc
  have hPc : P c = c := P_cinv hP g
  have hu : P' (J c) = J c := by rw [← hJP, hPc]
  have hTu : P' (T' (J c)) = P' (J g) := by
    rw [← hPc, hJT, hPc, P_T_cinv hP hK, hJP]
  calc J c = P' (J c) := hu.symm
    _ = cinv P' T' (T' (P' (J c))) := (cinv_T_P hP' hK' _).symm
    _ = cinv P' T' (P' (T' (J c))) := by rw [hu, cinv_P hP']
    _ = cinv P' T' (J g) := by rw [hTu, cinv_P hP']

end Compressed

end GridMaps
end CoreLean
