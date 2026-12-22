import EntropyLean.MathlibForPFR
import EntropyLean.MartonChainConst
import EntropyLean.PFRBridge
import EntropyLean.RigidityConst

/-!
# Improved constants from PFR's Marton constant 5 (roadmap item G4)

The paper works with the entropic Marton bound (35) at constant 6, producing the exponent 320
in Theorems 1.1, 1.2 and 8.2. `EntropyLean/PFRBridge.lean` supplies the same bound at constant 5
(`martonBoundConst_five`). The parametric development in `EntropyLean/MartonChainConst.lean`
then yields

  `martonRigidityConst 5 = 48 * 5 + 17 + 2 * logb 2 (1 + 5) = 257 + 2 * logb 2 6`.

Since `logb 2 6 < 3`, this is strictly less than 263. The theorems below record the resulting
improvements (no optimality is claimed).

What this file does NOT prove: anything new about the Marton bound itself.
-/

namespace EntropyLean

/-- The rigidity constant obtained from a Marton bound of constant 5. -/
def rigidityConst5 : ℝ := martonRigidityConst 5

theorem rigidityConst5_eq :
    rigidityConst5 = 257 + 2 * Real.logb 2 6 := by
  unfold rigidityConst5 martonRigidityConst
  ring

theorem rigidityConst5_lt_263 : rigidityConst5 < 263 := by
  have h6lt8 : (6 : ℝ) < 8 := by norm_num
  have hlog : Real.logb 2 6 < Real.logb 2 8 :=
    Real.logb_lt_logb_of_lt (by norm_num) h6lt8
  have h8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h8] at hlog
  have h2log : 2 * Real.logb 2 6 < 6 := by linarith
  rw [rigidityConst5_eq]
  linarith

/-- **Theorem 8.2 with constant 263** (strictly larger than `rigidityConst5`),
from the Marton bound of constant 5. -/
theorem weighted_family_rigidity_263 :
    WeightedFamilyRigidityConst.{0} 263 :=
  (weighted_family_rigidity_of_marton_const martonBoundConst_five (by norm_num)).mono
    rigidityConst5_lt_263.le

/-- **Theorem 1.1 with exponent 263** (in place of 320), from the Marton bound of constant 5. -/
theorem exponential_entropy_quotient_263
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (ε : ℝ) (hε : 0 < ε) (X : PMF V) :
    ∃ G : Submodule (ZMod 2) V,
      (Module.finrank (ZMod 2) G : ℝ) ≤ (2 : ℝ) ^ (263 * (1 + ε) / ε) * entropyBits X ∧
      entropyBits (X.map fun v => G.mkQ v) ≤
        (1 + ε) * entropyIncrement (X.map fun v => G.mkQ v) ∧
      entropyIncrement (X.map fun v => G.mkQ v) ≤ entropyIncrement X :=
  exponential_entropy_quotient_of_rigidity_const (by norm_num)
    weighted_family_rigidity_263 ε hε X

/-- **Theorem 1.2 with constant 263** (in place of 320), from the Marton bound of constant 5. -/
theorem sparse_rigidity_263
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (lam : ℝ) (hlam : 0 < lam ∧ lam < 1) (Z : PMF V)
    (hsparse : IsSparse lam Z) (hpos : 0 < entropyBits Z) :
    entropyDefect Z / entropyBits Z ≤ min 1 (263 / Real.logb 2 (1 / lam)) :=
  sparse_rigidity_of_family_rigidity_const weighted_family_rigidity_263 lam hlam Z
    hsparse hpos

end EntropyLean
