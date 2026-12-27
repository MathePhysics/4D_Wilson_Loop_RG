module

public import CoreLean.AxialReference
public import CoreLean.WilsonLoop.Lattice.GFieldCast
public import CoreLean.WilsonLoop.Lattice.StraightTransport

/-!
# Reading a path on a finer lattice in two steps

A path of a lattice read on the lattice whose spacing is `s` times smaller, and then on the
lattice whose spacing is `r` times smaller again, is the path read on the lattice whose spacing
is `r s` times smaller ([WL], before `def:loop-ensemble`: a loop of `𝕋_q` is read on every finer
lattice).  The two lattices have `r * (s * n)` and `r * s * n` sites per side, so that the
statement is one about the transports of a field and of its transport along the equality of the
sizes; in terms of the straight transports (`Config.straight`), the straight transports of the
straight transports are the straight transports.

## Main statements

* `CoreLean.WilsonLoop.refinePath_seg`: a straight path of `k` bonds read on the lattice `r` times
  finer is the straight path of `r k` bonds.
* `CoreLean.Config.straight_straight`, `CoreLean.WilsonLoop.GField.straight_straight`:
  `T^{(s)}(T^{(r)}(U)) = T^{(rs)}(U)`.
* `CoreLean.WilsonLoop.GField.hol_refinePath_refinePath`: the transport along a path read on the
  finer lattice in two steps.
* `CoreLean.WilsonLoop.GField.straightPow_eq_straight`, `GField.hol_refinePathPow`: the straight
  transports of the lattice `k` steps coarser (`GField.straightPow`, along `fineSize`) are the
  straight transports with the factor `L^k`, and the transport along `refinePathPow L k γ` is the
  transport along `refinePath (L ^ k) γ`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:loop-ensemble`,
  `sec:coarse-loop`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N n : ℕ}

open LatticePaths

namespace WilsonLoop

/-! ### Sites and straight paths -/

/-- The inclusions of a lattice in the lattices `s` times and then `r` times finer compose to the
inclusion in the lattice `r s` times finer. -/
theorem cast_scaleSite_scaleSite [NeZero n] (r s : ℕ) (x : Site n)
    (h : r * (s * n) = r * s * n) :
    (scaleSite r (scaleSite s x)).cast h = scaleSite (r * s) x := by
  have e : scaleSite r (scaleSite s x) =
      fun σ ↦ ((r * (s * (x σ).val) : ℕ) : ZMod (r * (s * n))) := by
    funext σ
    rw [scaleSite, scaleSite, ZMod.val_natCast, Nat.mul_mod_mul_left,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rw [e, Site.cast_natCast]
  funext σ
  exact congrArg (Nat.cast (R := ZMod (r * s * n))) (Nat.mul_assoc r s (x σ).val).symm

/-- The inclusion of a lattice in itself, read as the lattice `1` times finer. -/
theorem scaleSite_one [NeZero n] (x : Site n) : scaleSite 1 x = x.cast (one_mul n).symm := by
  rw [Site.cast_eq_natCast_val]
  funext σ
  exact congrArg (Nat.cast (R := ZMod (1 * n))) (Nat.one_mul (x σ).val)

/-- The image of a step `±e_ρ` in the lattice `r` times finer is `r` steps. -/
theorem scaleSite_dvec [NeZero n] (r : ℕ) (ρ : Fin 4) (s : Bool) :
    scaleSite r (dvec ρ s : Site n) = r • (dvec ρ s : Site (r * n)) := by
  cases s
  · simp only [dvec, Bool.false_eq_true, ↓reduceIte, scaleSite_neg, scaleSite_unit, smul_neg]
  · simp only [dvec, ↓reduceIte, scaleSite_unit]

/-- **A straight path read on the finer lattice is a straight path**: the path of `k` bonds from
`x` in the direction `±e_ρ`, read on the lattice `r` times finer, is the path of `r k` bonds from
the image of `x`. -/
theorem refinePath_seg [NeZero n] (r : ℕ) [NeZero (r * n)] (ρ : Fin 4) (s : Bool) :
    ∀ (k : ℕ) (x : Site n), refinePath r (seg ρ s x k) = seg ρ s (scaleSite r x) (r * k)
  | 0, _ => rfl
  | k + 1, x => by
    change refineBond r ⟨x, ρ, s⟩ ++ refinePath r (seg ρ s (x + dvec ρ s) k) = _
    rw [refinePath_seg r ρ s k, refineBond_eq_seg, Nat.mul_succ, Nat.add_comm,
      AxialReference.seg_add, scaleSite_add, scaleSite_dvec]

end WilsonLoop

/-! ### The straight transports of the straight transports -/

namespace Config

open WilsonLoop

/-- The transport of a transported configuration along a straight path from a transported
site. -/
theorem hol_seg_cast {n' : ℕ} (h : n = n') (U : Config N n) (ρ : Fin 4) (s : Bool) (x : Site n)
    (k : ℕ) : (U.cast h).hol (seg ρ s (x.cast h) k) = U.hol (seg ρ s x k) := by
  subst h
  rfl

/-- **The straight transports of the straight transports are the straight transports**: for a
configuration of the lattice with `r * (s * n)` sites per side, the transports along the straight
paths of `s` bonds of the transports along the straight paths of `r` bonds are the transports
along the straight paths of `r s` bonds. -/
theorem straight_straight [NeZero n] (r s : ℕ) [NeZero (s * n)] [NeZero (r * (s * n))]
    (U : Config N (r * (s * n))) (h : r * (s * n) = r * s * n) :
    (U.straight r).straight s = (U.cast h).straight (r * s) := by
  have : NeZero (r * s * n) := ⟨h ▸ NeZero.ne (r * (s * n))⟩
  funext μ y
  rw [straight_apply, hol_straight, refineBond_eq_seg, refinePath_seg, straight_apply,
    refineBond_eq_seg, ← cast_scaleSite_scaleSite r s y h, hol_seg_cast]

end Config

namespace WilsonLoop

namespace GField

variable {G : GaugeGroup N}

/-- **The straight transports of the straight transports are the straight transports**
(`Config.straight_straight`). -/
theorem straight_straight [NeZero n] (r s : ℕ) [NeZero (s * n)] [NeZero (r * (s * n))]
    (V : GField G (r * (s * n))) (h : r * (s * n) = r * s * n) :
    (V.straight r).straight s = (V.cast h).straight (r * s) := by
  funext μ y
  refine Subtype.ext ?_
  have e := congrFun (congrFun (Config.straight_straight r s V.toConfig h) μ) y
  rw [← toConfig_cast] at e
  exact e

/-- **The transport along a path read on the finer lattice in two steps**: for a gauge field of
the lattice with `r * (s * n)` sites per side and a path `γ` of the lattice with `n` sites per
side, the transport along `γ` read on the lattice `s` times finer and then `r` times finer is the
transport of the field, as a field of the lattice with `r * s * n` sites per side, along `γ` read
on the lattice `r s` times finer. -/
theorem hol_refinePath_refinePath [NeZero n] (r s : ℕ) [NeZero (s * n)] [NeZero (r * (s * n))]
    (V : GField G (r * (s * n))) (h : r * (s * n) = r * s * n) (γ : List (Bond n)) :
    V.hol (refinePath r (refinePath s γ)) = (V.cast h).hol (refinePath (r * s) γ) := by
  have : NeZero (r * s * n) := ⟨h ▸ NeZero.ne (r * (s * n))⟩
  rw [← hol_straight, ← hol_straight, straight_straight r s V h, hol_straight]

/-- The straight transports commute with the transport along an equality of the sizes of the
coarse lattices. -/
theorem straight_cast {L m m' : ℕ} (e : m = m') (V : GField G (L * m)) :
    (V.straight L).cast e = (V.cast (congrArg (L * ·) e)).straight L := by
  subst e
  rfl

/-- The straight transports along an equality of the factors. -/
theorem straight_cast_factor {r r' : ℕ} (e : r = r') (V : GField G (r * n)) :
    (V.cast (congrArg (· * n) e)).straight r' = V.straight r := by
  subst e
  rfl

/-- The straight transports with the factor `1` are the field itself. -/
theorem straight_one_factor [NeZero n] (V : GField G (1 * n)) :
    V.straight 1 = V.cast (one_mul n) := by
  have : NeZero (1 * n) := ⟨by rw [one_mul]; exact NeZero.ne n⟩
  funext μ y
  rw [cast_apply_eq, ← scaleSite_one]
  change V.hol [⟨scaleSite 1 y + ((0 : ℕ) : ℤ) • unit (1 * n) μ, μ, true⟩] = _
  rw [hol_cons, val_pos]
  simp [hol_eq_prod]

variable {L : ℕ} [NeZero L] [NeZero n]

/-- **The straight transports of the lattice `k` steps coarser are the straight transports with
the factor `L^k`**, of the field read as a field of the lattice with `L^k n` sites per side
(`fineSize_eq`). -/
theorem straightPow_eq_straight :
    ∀ (k : ℕ) (V : GField G (fineSize L n k)) (h : fineSize L n k = L ^ k * n),
      straightPow L k V = (V.cast h).straight (L ^ k)
  | 0, V, h => by
    have key : ∀ (V' : GField G n) (h' : n = 1 * n), V' = (V'.cast h').straight 1 :=
      fun V' h' ↦ by
        rw [straight_one_factor, cast_cast]
        rfl
    exact key V h
  | k + 1, V, h => by
    have hk : fineSize L n k = L ^ k * n := fineSize_eq L n k
    have hne : NeZero (L ^ k * n) := ⟨hk ▸ NeZero.ne (fineSize L n k)⟩
    have hne' : NeZero (L * (L ^ k * n)) := ⟨mul_ne_zero (NeZero.ne L) (NeZero.ne _)⟩
    have ha : L * (L ^ k * n) = L * L ^ k * n := (mul_assoc L (L ^ k) n).symm
    have hL : L * fineSize L n k = L * (L ^ k * n) := congrArg (L * ·) hk
    have key : ∀ (V' : GField G (L * fineSize L n k)) (h' : L * fineSize L n k = L ^ (k + 1) * n),
        straightPow L k (V'.straight L) = (V'.cast h').straight (L ^ (k + 1)) := fun V' h' ↦
      calc straightPow L k (V'.straight L)
          = ((V'.straight L).cast hk).straight (L ^ k) := straightPow_eq_straight k _ hk
        _ = ((V'.cast hL).straight L).straight (L ^ k) := by rw [straight_cast (L := L) hk V']
        _ = ((V'.cast hL).cast ha).straight (L * L ^ k) := straight_straight L (L ^ k) _ ha
        _ = (V'.cast (hL.trans ha)).straight (L * L ^ k) := by rw [cast_cast]
        _ = ((V'.cast (hL.trans ha)).cast (congrArg (· * n) (pow_succ' L k).symm)).straight
              (L ^ (k + 1)) := (straight_cast_factor (pow_succ' L k).symm _).symm
        _ = (V'.cast h').straight (L ^ (k + 1)) := by rw [cast_cast]
    exact key V h

/-- **The transport along a path read on the lattice `k` steps finer** is the transport of the
field, as a field of the lattice with `L^k n` sites per side, along the path read on the lattice
`L^k` times finer: `refinePathPow L k` and `refinePath (L ^ k)` are the same paths. -/
theorem hol_refinePathPow (k : ℕ) (V : GField G (fineSize L n k))
    (h : fineSize L n k = L ^ k * n) (γ : List (Bond n)) :
    V.hol (refinePathPow L k γ) = (V.cast h).hol (refinePath (L ^ k) γ) := by
  have hne : NeZero (L ^ k * n) := ⟨h ▸ NeZero.ne (fineSize L n k)⟩
  rw [← hol_straightPow, straightPow_eq_straight k V h, hol_straight]

end GField

end WilsonLoop

end CoreLean
