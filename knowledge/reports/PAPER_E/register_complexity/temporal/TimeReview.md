# Messaufbau und Zeitvergleich in Paper E

Grundlage ist der lokale Quellstand `f8363d532d6ba5361326a4e52cc1867608aeac04`. Alle Projektpfade gelten ab der Wurzel dieses Stands. Die beiden neuen Module sind Prüfstudien. Die Katalogstände unten beziehen sich auf `knowledge/CNNA_CHANGE_LIST.md` dieser Fassung.

## 1. Was die kalibrierte Dynamik an zwei Zeiten liefert

Es gelten die Hypothesen aus `knowledge/reports/PAPER_E/register_apparatus`. Der Bezugspunkt $p$ ist beliebig, der Site-Parameter erfüllt $g.\mathrm{arity}=0$ und $g.\mathrm{arity}\le f$. Die Eingänge $a,b$ liegen in `TreeR QStar`. Der Start ist `ffDRPSourceOnly`, die Entwicklung `ffDRPProtectedRounds`. Setze $c=\mathrm{ffRecordSelfAmplitude}(g,f)$ und $G=2c^2(1+c^4)$. Weder Normierung noch ein nichtverschwindender Eingang sind für die Identitäten erforderlich.

`PHASE_III/Phase3_0187/GenesisDRPSourceCalibration.lean` liefert mit `ff_drp_source_calibrated_vectors` den vollständigen Endvektor. Die CL-300-Studie ergänzt in `RegisterHistory.lean` und `FullLedger.lean` die Sätze `all_writes`, `ledger_support` und `finite_ledger`. Im Zustand nach $4+n$ Runden sind ausschließlich die folgenden Zeilen möglich.

| Alter | Schreibvorgang | Ausgelesenes Paar |
|---|---|---|
| $n$ | Übergang von Runde 3 nach 4 | $u=(-ca,cb)$ |
| $n+1$ | Übergang von Runde 2 nach 3 | $v=(c^3a,-c^3b)$ |

Die Alterskoordinate nimmt in jeder folgenden Runde um eins zu. Die beiden Schreibvorgänge gehören zu einer einzelnen Präparation. Die Verlängerung der Speicherzeit erzeugt keine weiteren Kontaktversuche.

## 2. Signierte Korrelation und die vorhandene Antwort aus Paper H

`PacketTime.lean` verwendet den Namensraum `LocalStar.Rootless.PortBridge.PacketTime`. Die Originaldefinitionen stammen aus `knowledge/reports/PAPER_H/relational_motion/src`. Für ein Paar $(x,y)$ sind die beiden Ablesungen in `RelativeClock.lean` gleich $2x^2,2y^2$. `ModeClock.compareRate` ist $2xy$. Nach `ModeClock.rate_from_ports` entspricht dies der Differenz der beiden quadratischen Ablesungen von Summen- und Differenzport. `port_difference` summiert diese Identität. Die Anwendung des Funktionals auf die realen Registerzeilen ist eine Wahl der Auswertung. Ein zusätzlicher physisch gekoppelter Vergleichsdetektor ist damit nicht gebaut.

Für beliebige endliche Profile $w_j=(x_j,y_j)$ seien $A=2\sum x_j^2$, $B=2\sum y_j^2$ und $T_\Sigma=2\sum x_jy_j$. Aus `PacketClock.lean`, Satz `CNNA.ModeClock.packet_clock`, folgt in `profile_defect`

$$
AB=T_\Sigma^2+4\sum_{i<j}(x_i y_j-y_i x_j)^2.
$$

Die entscheidende Einschränkung der Präparation ist $v=-c^2u$. `read_rows`, `aligned`, `spread_zero` und `weights` binden die beiden markierten Zeilen an alle ausgelesenen Alterskoordinaten und die originalen regionalen Energien. `saturated` und `signed_rate` ergeben für jeden Speicherhorizont

$$
A=E_A=Ga^2,\qquad B=E_B=Gb^2,\qquad T_\Sigma=-Gab,\qquad T_\Sigma^2=E_AE_B .
$$

Die Sättigung ist eine Konsequenz der gemeinsamen Pulsform. Die zwei Zeilen $(1,0),(0,1)$ hätten $A=B=2$, $T_\Sigma=0$ und Defekt 4. Dieses Vergleichsprofil liegt außerhalb der kalibrierten Familie.

Für die zeitlich geordneten Paarprodukte setze $C_{AB}(0)=u_Au_B+v_Av_B$, $C_{AB}(1)=v_Au_B$ und $C_{BA}(1)=v_Bu_A$. `lag_law` beweist $C_{AB}(1)=C_{BA}(1)$ und

$$
(1+c^4)\big(C_{AB}(1)+C_{BA}(1)\big)=-c^2 T_\Sigma,
\qquad T_\Sigma=2C_{AB}(0).
$$

Für $c=-3/4$, $a=1$, $b=-1$ sind $C_{AB}(0)=3033/4096$ und $C_{AB}(1)=-81/256$. Bei $b=1$ wechseln beide Vorzeichen. Das sind unzentrierte Amplitudenprodukte ohne probabilistische Mittelung. Insbesondere wäre ein negatives Paarprodukt als Koinzidenzwahrscheinlichkeit ungeeignet.

**Informationsverlust.** `same_intensities` zeigt für $(a,b)$ und $(a,-b)$ identische quadratische Geschichten beider Register über sämtliche Runden und Speicherplätze, einschließlich der Schreibphase. `polarity` liefert für das konkrete Gerät und $a=1,b=\pm1$ entgegengesetzte Antworten $T_\Sigma=\mp3033/2048$. Daher kann selbst eine beliebige gemeinsame Funktion der vollständigen Intensitätsgeschichten diese signierte Antwort für alle Eingänge nicht rekonstruieren. Genau dies beweist `no_rate_decoder` für jedes $n$. Die Änderung des Vorzeichens von $b$ ist eine Änderung der Präparation. Dieser Satz liefert kein Verfahren zur Auswahl einer Seite bei fester Präparation.

**Bedingter Zeitvergleich.** Für $T_\Sigma>0$ konstruiert `register_boost` mittels `RelativeClock.native_boost` aus der jüngeren Zeile ein Paar $g_\pm>0$ mit $g_+g_-=1$. Derselbe Boost realisiert $g_+T_\Sigma=E_A$ und $g_-T_\Sigma=E_B$. Im obigen positiven Beispiel gilt $g_+=g_-=1$. Bei einer dunklen Seite ist $T_\Sigma=0$. Die Deutung als Bewegung in Paper H erfordert zusätzlich das Eigenproblem und die Vergleichskopplung von `RelativeClock.moving_mode`. Diese Voraussetzungen sind für die zwei Registerzeilen hier nicht hergeleitet. Aus einer in der Speicherzeit konstanten Antwort ergibt sich allein keine fortlaufende Uhr.

## 3. Welche Zeit am gespeicherten Zustand ablesbar ist

Die produktiven Grundlagen sind `PHASE_III/Phase3_0247/CR56640a52PacketAge.lean` mit `age_iff` und `CR56640a52MemoryDuration.lean` mit `date_iff`, `reaches_iff`, `tick_interval`, `scale_ambiguity`. Die dortige Eindeutigkeit des Stempels gilt auf einer Bahn mit **einem** nichtverschwindenden gespeicherten Paket. `Dated` bedeutet, dass es ein im aktuellen Vektor sichtbares Alter mit diesem Stempel gibt. Wer die Aussage über eine einzige Zeile direkt auf den gesamten Aufbau überträgt, erhält eine falsche Eindeutigkeit.

`RegisterDuration.lean`, Namensraum `LocalStar.Rootless.RegisterDuration`, identifiziert mit `slot_eq` und `split_run` den tatsächlichen Zustand nach $4+n$ Runden als Summe der beiden vorhandenen `PacketAge.orbit`-Vektoren mit Daten $u,v$ und Alter $n,n+1$. Die Ablesung erfolgt über die ursprüngliche regionale Projektion und Modenpaarung von `PacketAge.sample`. `ages` und `dates` bestimmen die vollständige Menge der belegten Altersstellen und ihrer Stempel. Jede Nullzeile entfällt. Diese Einschränkung folgt aus der Ablesung.

Wähle die Dauer $h$ einer Runde und einen gemeinsamen `ResponseCone.Boost` $L=(L_+,L_-)$ mit $L_\pm>0$ und $L_+L_-=1$. Die vorhandene Funktion `MemoryDuration.elapsed` addiert $h$ genau $j$ Mal und ergibt $e_j$. Der Stempel ist $z_j=(L_+e_j,L_-e_j)$. Für die Dauerinterpretation sei $h>0$. Bei $G\ne0$ und $(a,b)\ne(0,0)$ erhält man nach `nonzero_dates` und `stamp_distinct` genau die zwei verschiedenen Stempel $z_n,z_{n+1}$.

**Verfolgung derselben Zeile.** Die Sätze `elapsed_add`, `lag_interval`, `dated_interval` geben für jedes Anfangsalter $i$ und jeden Abstand $k$ unabhängig vom Boost

$$
I(z_i,z_{i+k})=(z_{i+k,+}-z_{i,+})(z_{i+k,-}-z_{i,-})=e_k^2.
$$

**Ohne Festlegung der Zeile.** Für zwei vollständige Zustände nach $4+n$ und $4+n+m$ Runden mit $m\ge1$ liefert `exact_intervals` unter denselben Nichtnullbedingungen die exakte Menge aller paarweise erreichbaren Werte

$$
\{e_{m-1}^2,\ e_m^2,\ e_{m+1}^2\}.
$$

Der Beweis zeigt beide Richtungen. Die beiden äußeren Werte entstehen durch Wechsel der betrachteten Zeile. Bei unmittelbar aufeinanderfolgenden Zuständen ergeben sich $0,h^2,4h^2$. Der Wert null vergleicht zwei verschiedene Schreibvorgänge am jeweils gleichen Alter. Er besagt keine verschwindende Dauer zwischen zwei Runden. Schon dieser Aufbau verlangt daher eine Regel dafür, welche Spur verfolgt wird. Die Wahl der Zeiteinheit bleibt unabhängig. `MemoryDuration.scale_ambiguity` vergleicht zwei verschiedene Zeiteinheiten bei identischer Ordnungsinformation.

## 4. Drei getrennte Aussagen zur Geometrie

1. **Zentren der Speichermoden auf Ω.** In `PHASE_II/RESEARCH_R237_GENESIS_DYNAMICS/R237_HeightResponse.lean` beweisen `r237_height_interval` und `r237_height_response_square_defect` für die Höhe $H=U-D$ und Antwortlänge $R=U+D$ den Defekt $H^2-R^2=-4DU$. Das neue Modul `CausalRead.lean` identifiziert die Zentren der echten Registermoden. `opposite_clocks` liefert zwischen den Ästen für Modenindizes $j,k$ den strikt negativen Wert $-4(j+1)(k+1)$. `same_clocks` ergibt null entlang desselben Asts. Bei gleichem Zentrum liegt der Nullvektor vor. Die Höhe der führenden Moden unterscheidet sich bei einem Schreibabstand $k$ um $2k$ Kanten. Weiteres gemeinsames Altern erhöht die Antwortlänge pro Runde um vier Kanten, während der Höhenunterschied unverändert bleibt. Dies zeigen `lag_from_height`, `lag_response_growth` und `lag_read`. Ein positiver Defekt ist für diese konkrete Größenkombination ausgeschlossen.
2. **Lokale Lorentzform.** `PHASE_III/Phase3_0106/HeightLorentz.lean` liefert in `cnna_centered_height_sq_exact` und `cnna_centered_height_timelike` für den zentrierten Höhenvektor der lokalen Viererstruktur das positive Quadrat $4/5$. Sein Träger und seine gerichtete Paarung unterscheiden sich vom Defekt zweier Baumadressen.
3. **Zeitstempel mit zusätzlich gegebenen Ortsmarken.** `PHASE_III/Phase3_0246/CR66c3a130ConeTime.lean` definiert `NullPair`, `Event`, `interval`, `transverse`, `square` und `future`. `boost_interval` und `coord_interval` erhalten das Intervall bzw. identifizieren es mit $\Delta t^2-\Delta x^2$. `frame_interval` setzt für die Einbettung zusätzlich einen markierten Rahmen und einen selbstadjungierten Operator mit vorgeschriebener Wirkung voraus. Werden zwei transversale Ortsmarken $q,r$ in derselben Einheit vorgegeben, ergeben `RegisterDuration.marked_interval`, `marked_future` und `interval_classes` auf dieser Ebene

$$
S((z_i,q),(z_{i+k},r))=e_k^2-\|r-q\|^2.
$$

Für verschiedene Ereignisse ist das Intervall zeitartig bei positivem, lichtartig bei verschwindendem und raumartig bei negativem Vorzeichen. Bei $h>0$ gilt die gerichtete Zukunftsrelation genau für $\|r-q\|^2\le e_k^2$. Für $k>0$ garantiert `stamp_distinct` verschiedene Stempel. Für $k=0$ und $q=r$ fallen die Punkte zusammen. Die formalen Äquivalenzen liefern kein Entscheidungsverfahren für beliebig gegebene reelle Vergleichsdaten.

Die beiden Nullkoordinaten kodieren eine Zeit- und eine Raumkomponente. Sie begründen keine zweite unabhängige physikalische Zeit. Weder der Abstand der späteren Speicherzentren noch die Orthogonalität der Register bestimmt die transversale Distanz zweier Detektororte. Für eine physikalische Koinzidenzaussage fehlen die tatsächliche Orts- und Taktkalibrierung der Ereignisse sowie die Kopplung der Ablesevorgänge an diese Orte. Auch die zeitlichen Amplitudenprodukte aus Abschnitt 2 erzeugen für sich keine binären Ereignisse.

## 5. Reichweite und Prüfung

Die Zuordnung der beiden Vergleiche bleibt prüfbar. Wählt man bei positiver Antwort den aus `register_boost` gewonnenen Boost zur Datierung, bleibt das Intervall für denselben Altersabstand nach `lag_interval` unverändert. Würde man zusätzlich $h=T_\Sigma$ setzen, so entspräche ein Schritt in Nullkoordinaten genau $(E_A,E_B)$. Eine gemeinsame Amplitudenskalierung mit Faktor $r$ würde diese Dauer mit $r^2$ skalieren. Bei einer Vorzeichenumkehr in einer Spur würde sie sogar die Orientierung wechseln. Diese zusätzliche Eichung wird hier nicht vorgenommen.

Im ausgewerteten Katalog sind die Vorarbeiten `CR-chatgpt-56640a52a9cd412787f4334c28c6f63f` zur Speicherzeit und `CR-chatgpt-66c3a1308a784c0abb33c78e6b539e7c` zum Antwortkegel abgeschlossen. Die Aufgaben `CR-chatgpt-03dc414becd34a14a4168b9a4c443c15` zur lokal ablesbaren Dauer und `CR-chatgpt-490a618999d646098446181686acc2b4` zur Detektorzeit sind offen. CL-292 und CL-293 stehen auf `partial`, CL-300 auf `open`. Das ist der Stand der genannten lokalen Basis.

Die 26 öffentlichen Sätze in `PacketTime.lean` und `RegisterDuration.lean` wurden lokal mit Lean 4.35.0 und Warnungen als Fehler übersetzt. Die Axiomabfragen lieferten höchstens `propext` und `Quot.sound`. Beide Modulprüfungen mit `leanchecker --verbose` waren erfolgreich. Zusatzkontrollen mit exakter Bruchrechnung erfassten 216 Tripel $(c,a,b)$ einschließlich der Nullfälle sowie 441 Kombinationen von Anfangsalter, Rundendifferenz, Dauer und reziproken Faktoren. Sie überprüfen die ausgewerteten algebraischen Formeln. Eine unabhängige Prüfung der neuen Lean-Beweise oder eine experimentelle Kalibrierung ist damit nicht erfolgt.
