import MsDefs

/-! Target shapes of Mellin. Statements only. -/

namespace ArcsMS

/-- Mstt: lem:mstt (lines 849-868) from the four named inputs. -/
def Mstt : Prop := KhaleZF → FordHurwitz → SWIK → MuPNT → MsttBody

/-- Mellin: lem:mellin (lines 870-879) from lem:mstt. -/
def Mellin : Prop := MsttBody → MellinBody

/-- MuKF: `MuPNT` from Khale's and Ford's theorems, which removes it as a named input. -/
def MuKF : Prop := KhaleZF → FordHurwitz → MuPNT

end ArcsMS
