# Сверка отдельных положений книги с Lean

Для каждой из 272 позиций указано одно проверенное положение. Использовано 256 разных теорем. Одна теорема может относиться к нескольким пунктам. Разбор параграфа может содержать дополнительные доказательства.

После номера главы и параграфа идут пункт и при наличии вложенный номер. Знак § обозначает параграф без нумерованных пунктов. Координаты взяты из [указателя PDF](BookText.md). Ссылка на теорему относится только к указанному вопросу.

В [методике](BookText.md) приведены команды проверки и границы общего вывода.

| Позиция | Страница и строка | Разбор § | Ссылка на Lean | Границы проверки |
|---|---|---|---|---|
| 1.1/1 | 9:28 | [Разбор](BookText.md) | [openingDefeatsRestraint](../Obligations/Basic.lean#L18) | Нарушение запрета открыть магазин при заданном периоде |
| 1.1/2 | 12:31 | [Разбор](BookText.md) | [confirmed](BookRewardOrigin.lean#L34) | Награда и расходы при заданных фактах и сумме, без оценки размера |
| 1.1/3 | 16:4 | [Разбор](BookText.md) | [all_six](BookTextConduct.lean#L50) | Шесть ситуаций при полном наборе условий примера |
| 1.2/1 | 21:24 | [Разбор](BookPriority.md) | [chosen_exact](BookPrioritySearch.lean#L49) | Первый применимый уровень по одному вопросу при заданном порядке |
| 1.2/2 | 22:26 | [Разбор](BookPriority.md) | [scope311](BookPriorityLedger.lean#L9) | Частичный возврат обогащения при заданной квалификации |
| 1.2/3 | 23:7 | [Разбор](BookPriority.md) | [accord_joint](BookPriorityBranches.lean#L84) | Отступное при реституции в пределах заданных ограничений |
| 1.3/1 | 24:6 | [Разбор](BookParties.md) | [ambiguity_exact](BookPartiesUnknown.lean#L29) | Неопределённость кредитора при непустом наборе версий об одном лице |
| 1.3/2 | 26:6 | [Разбор](BookParties.md) | [purchase_exact](BookPartiesMutual.lean#L31) | Встречные роли в купле-продаже при разных сторонах |
| 1.3/3 | 27:38 | [Разбор](BookParties.md) | [named_surety](BookPartiesBenefits.lean#L50) | Упоминание постороннего как поручителя в примере |
| 1.4/1 | 29:10 | [Разбор](BookRemedies.md) | [buyer_exact](BookRemediesGoods.lean#L28) | Выбор покупателя в примере с качеством товара |
| 1.4/2 | 30:28 | [Разбор](BookRemedies.md) | [first_exact](BookRemediesBinding.lean#L50) | Первое допустимое заявление при фиксированных условиях |
| 1.5/§ | 31:10 | [Разбор](BookRemedies.md) | [never_compel](BookRemediesWork.lean#L34) | Предел требования замены в примере подряда |
| 1.6/1 | 32:6 | [Разбор](BookCoercion.md) | [no_order](BookCoercionWork.lean#L35) | Исключение понуждения к ремонту в авторском прочтении |
| 1.6/2 | 34:38 | [Разбор](BookCoercion.md) | [amounts_exact](BookCoercionMoney.lean#L25) | Астрент и дополнительные расходы в двух вариантах примера |
| 2.1/§ | 37:10 | [Разбор](BookRanks.md) | [proper_exact](BookRanksSources.lean#L41) | Совпадение предложения с выбранными стандартами для каждого вопроса |
| 2.2/1 | 38:41 | [Разбор](BookRanks.md) | [single_scope](BookRanksPact.lean#L43) | Предел согласованных перечислений младших кредиторов |
| 2.2/2 | 41:18 | [Разбор](BookRanks.md) | [once](BookRanksBanks.lean#L73) | Однократный учёт платежа в сумме требований |
| 2.2/3 | 42:11 | [Разбор](BookRanks.md) | [outsider](BookRanksPact.lean#L51) | Должник вне состава участников соглашения |
| 2.3/§ | 42:40 | [Разбор](BookTerms.md) | [assignment_exact](BookTermsExpenses.lean#L31) | Согласуемость распределения расходов после толкования источников |
| 2.4/1 | 43:43 | [Разбор](BookTerms.md) | [extends_origin](BookTermsAuthority.lean#L42) | Источник права на одностороннее действие в классифицированных случаях |
| 2.4/2 | 44:28 | [Разбор](BookTerms.md) | [mixed](BookTermsAuthority.lean#L49) | Пределы договорной оговорки при разном статусе сторон |
| 2.4/3 | 46:44 | [Разбор](BookTerms.md) | [subscription_exact](BookTermsFees.lean#L51) | Плата в примере подписки |
| 2.5/§ | 47:41 | [Разбор](BookTerms.md) | [joint_part](BookTermsParts.lean#L45) | Совместимость проверки делимости с прежним правилом о частях |
| 2.6/1 | 49:12 | [Разбор](BookReceipt.md) | [actual_receipt](BookReceiptRisk.lean#L70) | Условия полного зачёта наличных к дате среза |
| 2.6/2 | 51:6 | [Разбор](BookReceipt.md) | [special](BookReceiptWait.lean#L22) | Запрос нотариального подтверждения при простой письменной форме |
| 2.7/1 | 52:32 | [Разбор](BookPayer.md) | [extension](BookPayerOffer.lean#L13) | При наличии возложения результат совпадает с базовой проверкой |
| 2.7/2 | 54:20 | [Разбор](BookPayer.md) | [garden_cases](BookPayerTests.lean#L10) | Пример принятия исполнения без возложения до и после просрочки |
| 2.7/3 | 55:43 | [Разбор](BookPayer.md) | [personal](BookPayerOffer.lean#L30) | Личное исполнение и отсутствие просрочки кредитора в примере |
| 2.7/4 | 57:5 | [Разбор](BookPayer.md) | [offset_exact](BookPayerMethods.lean#L31) | Событие зачёта при заданной обязанности принять |
| 2.7/5 | 58:27 | [Разбор](BookPayer.md) | [moved_exact](BookPayerShares.lean#L21) | Переход доли требования при заданных фактах |
| 2.7/6 | 61:15 | [Разбор](BookPayer.md) | [separate_claims](BookPayerDefects.lean#L18) | Различение дефекта исполнения и собственной просрочки продавца |
| 2.8/1 | 63:3 | [Разбор](BookClock.md) | [advance_dates](BookClockAdvance.lean#L43) | Срок от даты полного аванса |
| 2.8/2 | 65:30 | [Разбор](BookClock.md) | [demand_schedule](BookClockDemand.lean#L30) | Расписание после востребования |
| 2.9/§ | 67:41 | [Разбор](BookEarly.md) | [setoff_at_offer](EarlyPerformanceConsistency.lean#L52) | Срок для зачёта при раннем предложении |
| 2.10/1 | 69:12 | [Разбор](BookSite.md) | [one_place](BookSiteInitial.lean#L70) | Единственность места при согласованных указаниях |
| 2.10/1/1 | 69:37 | [Разбор](BookSite.md) | [six](BookSiteInitial.lean#L40) | Недвижимость по месту нахождения |
| 2.10/1/2 | 70:13 | [Разбор](BookSite.md) | [six](BookSiteInitial.lean#L40) | Передача при перевозке по заданному месту |
| 2.10/1/3 | 70:29 | [Разбор](BookSite.md) | [six](BookSiteInitial.lean#L40) | Известное место для передачи предпринимателем |
| 2.10/1/4 | 70:42 | [Разбор](BookSite.md) | [six](BookSiteInitial.lean#L40) | Наличные по адресу кредитора |
| 2.10/1/5 | 71:9 | [Разбор](BookSite.md) | [six](BookSiteInitial.lean#L40) | Безналичный платёж при заданном месте банка |
| 2.10/1/6 | 71:32 | [Разбор](BookSite.md) | [six](BookSiteInitial.lean#L40) | Остальные случаи по адресу должника |
| 2.10/2 | 72:28 | [Разбор](BookSite.md) | [allocation](BookSiteMoves.lean#L75) | Дополнительные расходы и риски при изменении места |
| 2.11/1 | 74:11 | [Разбор](BookFX.md) | [rubles](BookMediumRule.lean#L20) | Номинальная сумма в рублях без конвертации |
| 2.11/2 | 74:32 | [Разбор](BookFX.md) | [defaults](BookFXPolicy.lean#L35) | Официальный курс на день платежа при отсутствии иных указаний |
| 2.11/3 | 75:36 | [Разбор](BookFX.md) | [direct](BookMediumReadings.lean#L30) | Платёж непосредственно в иностранной валюте при заданной допустимости |
| 2.12/1 | 76:19 | [Разбор](BookYield.md) | [charges](BookYieldPeriod.lean#L27) | Условия начисления 20 единиц в заданном периоде |
| 2.12/2 | 78:40 | [Разбор](BookYield.md) | [increased](BookYieldTests.lean#L10) | Увеличение базы при согласованной капитализации |
| 2.13/§ | 79:23 | [Разбор](BookLiving.md) | [ledger_conserves](MaintenanceConsistency.lean#L79) | Баланс платежей по двум периодам при заданной индексации |
| 2.14/§ | 80:41 | [Разбор](BookQueue.md) | [component_balance](PerformanceCostConsistency.lean#L21) | Остатки компонентов при заданной очередности |
| 2.15/1 | 82:36 | [Разбор](BookImpute.md) | [priority](BookImputeChoice.lean#L58) | Своевременное указание должника для пары долгов |
| 2.15/2 | 84:23 | [Разбор](BookImpute.md) | [unsecured](BookImputeChoice.lean#L66) | Приоритет необеспеченного долга в паре |
| 2.15/3 | 85:12 | [Разбор](BookImpute.md) | [exact_shares](BookImputeGroup.lean#L18) | Распределение в представимых пропорциях |
| 2.16/1 | 86:28 | [Разбор](BookSlot.md) | [after_deadline](BookSlotHolder.lean#L22) | Преемник права выбора при пропуске срока должником |
| 2.16/2 | 87:34 | [Разбор](BookSlot.md) | [after_deadline](BookSlotHolder.lean#L22) | Переход выбора после пропуска срока другой стороной |
| 2.17/1 | 88:11 | [Разбор](BookStart.md) | [after_start](BookStartCourse.lean#L56) | Предел требования после начала исполнения в реконструкции |
| 2.17/2 | 88:33 | [Разбор](BookStart.md) | [presumption](BookStartPresumption.lean#L24) | Состав доступных требований при неопределённости вида обязательства |
| 2.18/§ | 89:23 | [Разбор](BookMatrix.md) | [witness_iff](BookMatrixModel.lean#L44) | Распределение долей по заданным итогам и платежам |
| 2.19/1 | 91:32 | [Разбор](BookJointBasis.md) | [bases](BookJointBasisFacts.lean#L35) | Предпосылки солидарности в заданной модели |
| 2.19/2 | 93:13 | [Разбор](BookJointBasis.md) | [exception_scope](BookJointBasisTests.lean#L35) | Предпринимательский режим с исключением для одной стороны |
| 2.20/1 | 93:36 | [Разбор](BookDemand.md) | [any_group](BookDemandGroup.lean#L16) | Предъявление любой непустой группе в пределах остатка |
| 2.20/2 | 95:11 | [Разбор](BookDemand.md) | [exact_threshold](BookDemandHistory.lean#L43) | Порог остатка для последовательности событий |
| 2.21/§ | 96:4 | [Разбор](BookDefence.md) | [personal_event_preserves_other](PluralConsistency.lean#L100) | Граница действия личного возражения содолжника |
| 2.22/1 | 97:19 | [Разбор](BookLossShare.md) | [full](BookLossShareSettlement.lean#L42) | Освобождение всех при полном покрытии зачётом |
| 2.22/2 | 98:24 | [Разбор](BookLossShare.md) | [conserved](BookLossShareBurden.lean#L18) | Сохранение бремени при распределении потери |
| 2.22/3 | 100:21 | [Разбор](BookLossShare.md) | [form_independent](BookLossShareSettlement.lean#L37) | Сопоставление зачёта и платежа во внутренних расчётах |
| 2.23/1 | 101:14 | [Разбор](BookPriorityClaim.md) | [free_iff](BookPriorityClaimRoutes.lean#L8) | Свободный выбор при отсутствии действующих требований |
| 2.23/2 | 102:20 | [Разбор](BookPriorityClaim.md) | [delay](BookPriorityClaimTests.lean#L18) | Личная отсрочка в примере с двумя кредиторами |
| 2.23/3 | 103:18 | [Разбор](BookPriorityClaim.md) | [release](BookPriorityClaimTests.lean#L45) | Полное покрытие остатка одному кредитору |
| 2.23/4 | 103:41 | [Разбор](BookPriorityClaim.md) | [transfers](BookPriorityClaimDistribution.lean#L66) | Внутренние перечисления при заданном распределении |
| 2.24/1 | 104:24 | [Разбор](BookLodgeTrace.md) | [route_iff](BookLodgeTraceResult.lean#L38) | Условия обычного депозита в редакции книги |
| 2.24/1/1 | 106:7 | [Разбор](BookLodgeTrace.md) | [cause](BookLodgeTraceResult.lean#L28) | Отсутствие кредитора и получателя при невозможности исполнения |
| 2.24/1/2 | 106:20 | [Разбор](BookLodgeTrace.md) | [cause](BookLodgeTraceResult.lean#L28) | Недееспособность при отсутствии представителя |
| 2.24/1/3 | 106:30 | [Разбор](BookLodgeTrace.md) | [cause](BookLodgeTraceResult.lean#L28) | Очевидная неопределённость кредитора как входное условие |
| 2.24/1/4 | 106:42 | [Разбор](BookLodgeTrace.md) | [cause](BookLodgeTraceResult.lean#L28) | Уклонение и иная просрочка кредитора |
| 2.24/1.1 | 107:23 | [Разбор](BookLodgeTrace.md) | [route_iff](BookLodgeTraceResult.lean#L38) | Договорная ветвь при заданном месте и предмете |
| 2.24/2 | 108:23 | [Разбор](BookLodgeTrace.md) | [effects](BookLodgeTraceConsequences.lean#L6) | Эффект внесения по фазам депозита |
| 2.24/3 | 109:14 | [Разбор](BookLodgeTrace.md) | [refund](BookLodgeTraceConsequences.lean#L29) | Остаток цены после возврата |
| 2.25/§ | 111:20 | [Разбор](BookTrigger.md) | [exercise_iff](BookTriggerExercise.lean#L12) | Осуществление права через доставленное заявление при заданных датах |
| 2.26/1 | 114:24 | [Разбор](BookSynallagma.md) | [prepayment](BookSynallagmaTests.lean#L40) | Связь между поставкой и требованием предоплаты в примере |
| 2.26/2 | 115:13 | [Разбор](BookSynallagma.md) | [partition](BookSynallagmaProtection.lean#L34) | Разделение остатка при недопоставке |
| 2.26/3 | 117:13 | [Разбор](BookSynallagma.md) | [suit_iff](BookSynallagmaSuits.lean#L16) | Предел иска для однородной партии |
| 2.26/4 | 118:32 | [Разбор](BookSynallagma.md) | [scope_test](BookSynallagmaTests.lean#L14) | Приостановление до полного предоставления по договорному условию |
| 3.1/1 | 120:29 | [Разбор](BookAccessory.md) | [collateral](BookAccessoryBasis.lean#L20) | Акцессорные способы в пределах заданной классификации |
| 3.1/2 | 121:39 | [Разбор](BookAccessory.md) | [invalid](BookAccessoryPool.lean#L68) | Нулевое покрытие недействительным инструментом при фиксированном долге |
| 3.1/3 | 122:42 | [Разбор](BookAccessory.md) | [restitution](BookAccessoryBasis.lean#L34) | Обеспечение возврата при реституции |
| 3.1/4 | 124:21 | [Разбор](BookAccessory.md) | [closed](BookAccessoryBasis.lean#L28) | Нулевой остаток основного долга и отдельная ветвь независимой гарантии |
| 3.2/1 | 125:16 | [Разбор](BookForfeit.md) | [capped](BookForfeitTariff.lean#L8) | Расчёт с верхним пределом по заданному тарифу |
| 3.2/2 | 127:6 | [Разбор](BookForfeit.md) | [excuses](BookForfeitTests.lean#L18) | Исключение начисления по обстоятельствам примера |
| 3.3/§ | 128:4 | [Разбор](BookForfeit.md) | [form_iff](BookForfeitForm.lean#L38) | Проверка соглашения о неустойке для указанного нарушения |
| 3.4/1 | 129:27 | [Разбор](BookForfeit.md) | [floor](BookForfeitLaw.lean#L24) | Выбор тарифа при наличии законной неустойки |
| 3.4/2 | 130:15 | [Разбор](BookForfeit.md) | [raised_ok](BookForfeitCases.lean#L29) | Увеличение ставки в примере |
| 3.5/1 | 130:42 | [Разбор](BookForfeit.md) | [primary_review](BookForfeitReview.lean#L25) | Допустимость снижения при установленных предпосылках |
| 3.5/2 | 133:37 | [Разбор](BookForfeit.md) | [disputed](BookForfeitReview.lean#L31) | Влияние квалификации увеличенной законной неустойки |
| 3.5/3 | 134:29 | [Разбор](BookForfeit.md) | [offset_loss](BookForfeitJudgment.lean#L42) | Расчёт при зачётной неустойке и убытках |
| 3.6/1 | 135:34 | [Разбор](BookGuarantor.md) | [form_iff](BookGuarantorForm.lean#L18) | Проверки заключения при письменном соглашении |
| 3.6/2 | 138:19 | [Разбор](BookGuarantor.md) | [form_iff](BookGuarantorForm.lean#L18) | Законное основание передано как входной признак |
| 3.6/3 | 139:14 | [Разбор](BookGuarantor.md) | [selection](BookGuarantorForm.lean#L32) | Выбор заданного долга по сторонам и объёму обеспечения |
| 3.7/§ | 141:6 | [Разбор](BookGuarantor.md) | [writings](BookGuarantorTests.lean#L28) | Устное соглашение и пределы общего поручительства в примере |
| 3.8/1 | 141:24 | [Разбор](BookGuarantor.md) | [compare](BookSecurityGapsCore.lean#L10) | Совпадение доступных сумм при солидарном и субсидиарном порядке |
| 3.8/2 | 142:36 | [Разбор](BookGuarantor.md) | [one_limit](BookGuarantorLimit.lean#L15) | Общий предел для портфеля |
| 3.8/3 | 144:17 | [Разбор](BookGuarantor.md) | [both](BookGuarantorPair.lean#L19) | Внутренний расчёт двух совместных поручителей |
| 3.8/4 | 146:9 | [Разбор](BookGuarantor.md) | [positive](BookGuarantorLoss.lean#L21) | Условия положительного освобождения при утрате обеспечения |
| 3.9/1 | 147:36 | [Разбор](BookSubrogation.md) | [survives](BookSubrogationPlea.lean#L18) | Признание долга и отказ от возражений должником |
| 3.9/2 | 149:5 | [Разбор](BookSubrogation.md) | [can_refuse](BookSubrogationPlea.lean#L41) | Распределение одного встречного требования между двумя долгами в реконструкции |
| 3.9/3 | 149:42 | [Разбор](BookSubrogation.md) | [heir_example](BookSubrogationTests.lean#L13) | Риск поручителя в примере с наследством |
| 3.9/4 | 151:18 | [Разбор](BookSubrogation.md) | [priority_example](BookSubrogationTests.lean#L8) | Приоритет первоначального кредитора в выручке от залога |
| 3.9/5 | 152:29 | [Разбор](BookSubrogation.md) | [survives](BookSubrogationPlea.lean#L18) | Договорный запрет возражений при указанных позициях должника |
| 3.10/1 | 153:5 | [Разбор](BookSubrogation.md) | [interest_in_base](BookSubrogationTests.lean#L31) | Состав суммы для начисления процентов после платежа поручителем |
| 3.10/2 | 155:10 | [Разбор](BookSubrogation.md) | [interest_in_base](BookSubrogationTests.lean#L31) | Непереданные документы и передача обеспечения по поставке |
| 3.10/3 | 155:33 | [Разбор](BookSubrogation.md) | [special](BookSecurityGapsCore.lean#L16) | Специально установленная сумма заменяет параметры обычного расчёта |
| 3.11/1 | 156:9 | [Разбор](BookWarning.md) | [difference](BookWarningDuty.lean#L21) | Условие расхождения трактовок извещения о возражениях |
| 3.11/2 | 157:27 | [Разбор](BookWarning.md) | [posted_twice](BookWarningReport.lean#L20) | Последствия двух платежей в заданном журнале |
| 3.12/1 | 158:36 | [Разбор](BookDischarge.md) | [liquidation](BookDischargeParts.lean#L32) | Момент ликвидации в реконструкции |
| 3.12/2 | 161:5 | [Разбор](BookDischarge.md) | [fallback](BookDischargeConditions.lean#L11) | Сохранение прежних условий при несогласованном изменении без дробления |
| 3.12/3 | 163:20 | [Разбор](BookDischarge.md) | [ended_iff](BookDischargeSuccession.lean#L16) | Проверка прекращения при переводе долга |
| 3.12/4 | 164:27 | [Разбор](BookDischarge.md) | [succession_cases](BookDischargeTests.lean#L26) | Сопоставление видов правопреемства в примерах |
| 3.12/5 | 165:5 | [Разбор](BookDischarge.md) | [refusal_persists](BookDischargeConditions.lean#L33) | Последствия отказа принять исполнение |
| 3.12/6 | 165:26 | [Разбор](BookDischarge.md) | [dates](BookDischargeTests.lean#L36) | Проверка дат в примерах |
| 3.13/1 | 169:8 | [Разбор](BookPromise.md) | [evaluates](BookPromiseAmount.lean#L21) | Вычисление суммы по формуле модели |
| 3.13/2 | 170:20 | [Разбор](BookPromise.md) | [writing](BookPromisePaper.lean#L25) | Устная форма или недостоверное содержание записи |
| 3.13/3 | 171:8 | [Разбор](BookPromise.md) | [other](BookPromisePaper.lean#L19) | Ветвь правил поручительства для иного гаранта |
| 3.13/4 | 172:36 | [Разбор](BookPromise.md) | [review_iff](BookPromiseReview.lean#L9) | Условия проверки представленного документа |
| 3.13/5 | 174:39 | [Разбор](BookPromise.md) | [goods](BookPromiseTests.lean#L36) | Пример предоставления родовых вещей |
| 3.14/1 | 175:25 | [Разбор](BookAutonomy.md) | [separate](BookAutonomySeparate.lean#L12) | Независимость от изменений в обеспечиваемом отношении |
| 3.14/2 | 176:21 | [Разбор](BookAutonomy.md) | [unrelated](BookAutonomySeparate.lean#L6) | Иные сведения не меняют требования при неизменных поименованных фактах |
| 3.14/3 | 178:21 | [Разбор](BookAutonomy.md) | [permission](BookAutonomyPermission.lean#L10) | Условия зачёта требования от принципала |
| 3.15/1 | 178:37 | [Разбор](BookRevision.md) | [missing](BookRevokeForm.lean#L39) | Без полномочия отзыв отклонён для всех трёх форм сообщения в примере |
| 3.15/2 | 179:20 | [Разбор](BookRevision.md) | [form](BookRevokeForm.lean#L34) | Форма отзыва при четырёх вариантах оговорки и заданных свойствах сообщения |
| 3.15/3 | 179:41 | [Разбор](BookRevision.md) | [ordinary](BookRevokeEffect.lean#L12) | Получение согласия бенефициара в примере отзыва |
| 3.15/4 | 180:16 | [Разбор](BookRevision.md) | [agreed](BookRevisionAgreement.lean#L32) | Согласие принципала по затронутому полю в реконструкции |
| 3.16/1 | 180:37 | [Разбор](BookPair.md) | [transfer](BookPairSingle.lean#L37) | Проверка одной передачи вместе с основным требованием |
| 3.16/2 | 182:9 | [Разбор](BookPair.md) | [confirm](BookPairReport.lean#L32) | Подтверждение цепочки при заданной оговорке об уступке |
| 3.17/§ | 182:36 | [Разбор](BookDispatch.md) | [precise](BookDispatchUncertain.lean#L13) | Сравнение моментов при неопределённом порядке внутри дня |
| 3.18/1 | 183:24 | [Разбор](BookFiling.md) | [corrected](BookFilingExample.lean#L21) | Отсутствие акта в исправленной проверке предъявления |
| 3.18/2 | 184:22 | [Разбор](BookFiling.md) | [timely](BookFilingDeadline.lean#L7) | Проверка своевременности предъявления |
| 3.19/1 | 184:44 | [Разбор](BookExamination.md) | [immediate](BookExaminationNotice.lean#L33) | Извещение в заданной временной модели |
| 3.19/2 | 185:34 | [Разбор](BookExamination.md) | [clause](BookExaminationClock.lean#L39) | Условие о продолжительности проверки |
| 3.19/3 | 186:26 | [Разбор](BookExamination.md) | [robust](BookExaminationBundle.lean#L31) | Устойчивость вывода при вариантах проверки |
| 3.20/§ | 187:19 | [Разбор](BookBeneficiary.md) | [check_iff](BookBeneficiaryTests.lean#L12) | Согласуемость набора наблюдений об убытках в реконструкции |
| 3.21/1 | 188:31 | [Разбор](BookPause.md) | [refusal](BookPauseRoute.lean#L8) | Отказ при непустом списке причин |
| 3.21/2 | 189:31 | [Разбор](BookPause.md) | [justified](BookPauseAuthority.lean#L24) | Основания оправданного приостановления |
| 3.21/3 | 190:31 | [Разбор](BookPause.md) | [notice_deadline](BookPauseGrounds.lean#L35) | Срок извещения при известном конце проверки |
| 3.21/4 | 191:10 | [Разбор](BookPause.md) | [damages_test](BookPauseCases.lean#L38) | Пример возмещения убытков |
| 3.21/5 | 191:31 | [Разбор](BookPause.md) | [afterHold](BookSecurityGapsCore.lean#L34) | Платёж при достижении предела правомерного приостановления без оснований отказа |
| 3.22/1 | 192:16 | [Разбор](BookCap.md) | [exposureBounds](../Obligations/IndependentGuarantee.lean#L487) | Ограничение выплаты остатком гарантии и размером требования |
| 3.22/2 | 192:32 | [Разбор](BookCap.md) | [limited](BookCapLocal.lean#L20) | Ограничение при доказанном отсутствии умысла |
| 3.23/1 | 193:24 | [Разбор](BookRelease.md) | [possible](BookReleaseFirst.lean#L30) | Возможные первые события прекращения |
| 3.23/2 | 194:40 | [Разбор](BookRelease.md) | [return_test](BookReleaseTests.lean#L25) | Эффект возврата в заданной последовательности событий |
| 3.23/3 | 195:25 | [Разбор](BookRelease.md) | [knowledge_test](BookReleaseService.lean#L17) | Осведомлённость в примере уведомления |
| 3.24/1 | 195:42 | [Разбор](BookRecourse.md) | [formula](BookRecoursePayment.lean#L21) | Расчёт возмещения по одной выплате |
| 3.24/2 | 196:30 | [Разбор](BookRecourse.md) | [consent](BookRecourseTests.lean#L21) | Ограничение согласованной или соответствующей условиям частью платежа |
| 3.25/1 | 197:38 | [Разбор](BookEarnest.md) | [reads](BookEarnestAssessment.lean#L26) | Содержание волеизъявления при заданных доказательствах |
| 3.25/2 | 199:3 | [Разбор](BookEarnest.md) | [reads](BookEarnestAssessment.lean#L26) | Подтверждение письменной формы к дате среза |
| 3.25/3 | 199:23 | [Разбор](BookEarnest.md) | [presumption](../Obligations/EarnestMoney.lean#L49) | Презумпция аванса при положительном платеже и неясном назначении |
| 3.25/4 | 200:30 | [Разбор](BookEarnest.md) | [preliminary_test](BookEarnestTests.lean#L24) | Пример предварительного договора |
| 3.26/1 | 201:32 | [Разбор](BookDouble.md) | [standard](BookDoubleTests.lean#L22) | Возврат 50 при соглашении или невозможности в примере |
| 3.26/2 | 202:19 | [Разбор](BookDouble.md) | [outcomes](BookDoubleSymmetry.lean#L15) | Задаток и непокрытая часть убытков |
| 3.27/1 | 203:40 | [Разбор](BookReserve.md) | [linked](BookReserveTests.lean#L6) | Списание по подходящему долгу |
| 3.27/2 | 205:16 | [Разбор](BookReserve.md) | [close](BookReserveTests.lean#L32) | Остаток к возврату при закрытии фонда в примере |
| 3.27/3 | 205:40 | [Разбор](BookReserve.md) | [priority](BookReserveBalance.lean#L12) | Влияние порядка уменьшения фонда и зачёта в реконструкции |
| 3.27/4 | 206:24 | [Разбор](BookReserve.md) | [noInterest](BookSecurityGapsCore.lean#L23) | Ноль начислений при отсутствии условия об этом и корректном журнале |
| 3.28/§ | 207:13 | [Разбор](BookAsset.md) | [shares](BookAssetTests.lean#L31) | Пример с передачей акций |
| 4.1/1 | 208:35 | [Разбор](BookCosts.md) | [sources](BookPointClaimsTitle.lean#L11) | Сопоставление признаков сделки и законного основания |
| 4.1/2 | 210:8 | [Разбор](BookCosts.md) | [monetary_title](CessionAdmissionConsistency.lean#L29) | Денежная уступка и нарушение договорного запрета |
| 4.1/3 | 213:9 | [Разбор](BookCosts.md) | [last_advice](AssignmentNoticeConsistency.lean#L52) | Адресат исполнения по уведомлениям |
| 4.1/4 | 213:43 | [Разбор](BookCosts.md) | [outstanding](BookCostsBalance.lean#L41) | Остаток дополнительных расходов в реконструкции |
| 4.2/§ | 215:10 | [Разбор](BookPersonal.md) | [classified](BookPersonalMove.lean#L14) | Личный характер требования как заданный признак |
| 4.3/1 | 215:43 | [Разбор](BookPortion.md) | [whole](BookPointClaimsTitle.lean#L15) | Переход всего остатка при стандартном объёме |
| 4.3/2 | 218:6 | [Разбор](BookPortion.md) | [fraction](BookPortionRatio.lean#L11) | Точно представимая доля в единицах расчёта |
| 4.3/3 | 218:37 | [Разбор](BookPortion.md) | [boundaries](BookPortionTests.lean#L22) | Границы делимости в примере |
| 4.4/1 | 219:23 | [Разбор](BookLetters.md) | [outsider](BookPointClaimsTitle.lean#L19) | Сообщение от постороннего не учитывается как уведомление |
| 4.4/2 | 220:34 | [Разбор](BookLetters.md) | [boundary](BookLettersTrace.lean#L27) | Последний сообщённый переход при отсутствии следующих уведомлений |
| 4.4/3 | 221:13 | [Разбор](BookLetters.md) | [combined](BookCessionPapersAdvice.lean#L37) | При состоявшейся договорной уступке каждая непереданная позиция установленного перечня причитается приобретателю соответствующего звена. Учтены дополнительные передачи и неизменность платежей до проверяемых переходов |
| 4.5/§ | 221:39 | [Разбор](BookBoundary.md) | [check_iff](BookBoundaryCommon.lean#L25) | Совместимость возражений с общей датой уведомления |
| 4.6/1 | 222:36 | [Разбор](BookPriorityFund.md) | [intentionalLoss](../Obligations/StatutoryTransfer.lean#L52) | Пример с умышленным причинением ущерба |
| 4.6/2 | 224:5 | [Разбор](BookPriorityFund.md) | [nature](BookPointClaimsTitle.lean#L29) | Исключение трёх договорных правил при отсутствии специальных отступлений |
| 4.7/1 | 224:29 | [Разбор](BookAssent.md) | [requirements](BookPointClaimsTitle.lean#L35) | Совместная проверка отсутствия запрета, недостающих согласий и нарушений |
| 4.7/2 | 225:5 | [Разбор](BookAssent.md) | [identity](BookPointClaimsTitle.lean#L44) | Существенное значение личности и простая декларация в примере |
| 4.7/3 | 225:32 | [Разбор](BookAssent.md) | [monetary_title](CessionAdmissionConsistency.lean#L29) | Переход денежного требования при нарушении запрета |
| 4.7/4 | 226:42 | [Разбор](BookAssent.md) | [rule](BookAssentRule.lean#L46) | Сопоставление денежного и неденежного требования в примере |
| 4.7/5 | 228:4 | [Разбор](BookAssent.md) | [two](BookAssentTests.lean#L20) | Согласие оставшихся участников в примере |
| 4.8/1 | 228:28 | [Разбор](BookTriggerDate.md) | [delayedEvidence](BookTriggerDateTests.lean#L26) | Установление будущего требования по данным реестра |
| 4.8/2 | 229:28 | [Разбор](BookTriggerDate.md) | [scheduledAfterAcquisition](../Obligations/FutureClaim.lean#L180) | Граница перехода по моменту приобретения |
| 4.9/1 | 230:27 | [Разбор](BookRecording.md) | [combined](BookRecordingExact.lean#L9) | Совмещение нескольких требований к форме |
| 4.9/2 | 231:8 | [Разбор](BookRecording.md) | [registered](BookRecordingExact.lean#L22) | Регистрация в обычном режиме публичности |
| 4.10/1 | 231:30 | [Разбор](BookRemit.md) | [price](BookPointClaimsTerms.lean#L9) | Баланс и избыток по встречному предоставлению при известной цене |
| 4.10/2 | 232:42 | [Разбор](BookRemit.md) | [agreed](BookPointClaimsTerms.lean#L15) | При отсутствии специального закона выбран договорный порядок перехода |
| 4.10/3 | 233:31 | [Разбор](BookRemit.md) | [exact](BookRemitPool.lean#L17) | Диапазон сумм для передачи при неопределённых поступлениях |
| 4.11/1 | 234:14 | [Разбор](BookAwareness.md) | [separate](BookCessionRiskTests.lean#L33) | В продаже одного требования возврат цены при установленной недействительности и отдельное требование к цеденту по поручительству при неплатеже |
| 4.11/2 | 235:16 | [Разбор](BookAwareness.md) | [insufficient](BookPointClaimsTerms.lean#L35) | Недостаточный объём при двух вариантах обещанной суммы |
| 4.11/3 | 237:5 | [Разбор](BookAwareness.md) | [lossLimitedToAdditionalCost](../Obligations/AssignmentWarrantyRemedies.lean#L384) | Ограничение потери дополнительными затратами |
| 4.11/4 | 237:33 | [Разбор](BookAwareness.md) | [payment_risk](AssignmentRiskConsistency.lean#L42) | Риск исполнения при нескольких уступках |
| 4.12/1 | 238:32 | [Разбор](BookIncoming.md) | [twin](BookIncomingTwin.lean#L23) | Различение двух способов оформления перевода долга |
| 4.12/2 | 239:37 | [Разбор](BookIncoming.md) | [pending](BookIncomingTests.lean#L23) | Ожидание согласия и уведомления |
| 4.12/3 | 240:39 | [Разбор](BookIncoming.md) | [modes](BookIncomingTests.lean#L17) | Варианты ответственности в предпринимательском примере |
| 4.12/4 | 243:11 | [Разбор](BookIncoming.md) | [referral](BookDebtFormCore.lean#L70) | Для договора двух должников с согласием кредитора решение о переводе воспроизводится через проверку формы цессии при произвольных документах и обычном режиме регистрации |
| 4.13/§ | 243:29 | [Разбор](BookInvoke.md) | [distinction](BookInvokeTests.lean#L24) | Личное возражение и неоплата за принятие долга в примере |
| 4.14/1 | 245:11 | [Разбор](BookPledged.md) | [act_result](AssumedActConsistency.lean#L62) | Состояние требований при смене должника в заданном акте |
| 4.14/2 | 245:39 | [Разбор](BookPledged.md) | [status](BookPledgedTests.lean#L9) | Влияние согласия на обеспечение третьего лица |
| 4.14/3 | 246:39 | [Разбор](BookPledged.md) | [property](BookPledgedTests.lean#L20) | Судьба имущества при изменении собственника |
| 4.15/1 | 247:24 | [Разбор](BookInheritance.md) | [timeline](BookInheritanceTimeline.lean#L35) | История взыскания в пределах наследственного имущества |
| 4.15/2 | 248:6 | [Разбор](BookInheritance.md) | [Case.ordinaryIgnoresAssents](../Obligations/StatutoryDebt.lean#L216) | Независимость обычного законного перехода от согласий |
| 4.16/§ | 248:23 | [Разбор](BookPackage.md) | [casesOfWork](BookPackageTests.lean#L18) | Проверки передачи договора подряда при разных данных о делимости |
| 5.1/1 | 250:40 | [Разбор](BookRestored.md) | [noBreachNoSecondaryDuty](../Obligations/Damages.lean#L278) | Проверка отсутствия вторичной обязанности без нарушения |
| 5.1/2 | 253:12 | [Разбор](BookRestored.md) | [full_award](FullDamagesConsistency.lean#L50) | Итоговая сумма при полной установленной истории |
| 5.1/3 | 255:3 | [Разбор](BookRestored.md) | [price](BookPointLossPrice.lean#L13) | Применение специальной даты оценки с момента её наступления |
| 5.1/4 | 256:16 | [Разбор](BookRestored.md) | [costsSavedReduceLoss](../Obligations/DamageValuation.lean#L131) | Вычет сэкономленных расходов из дохода в примере |
| 5.1/5 | 257:6 | [Разбор](BookRestored.md) | [provedLossNeedsValuation](../Obligations/DamageValuation.lean#L134) | Отсутствие оценки при доказанной потере |
| 5.1/6 | 259:25 | [Разбор](BookRestored.md) | [threat](BookPointLossPrice.lean#L26) | Начало и окончание угрозы в примере с запретом действия |
| 5.2/1 | 261:17 | [Разбор](BookSpread.md) | [difference_result](CoverPriceConsistency.lean#L45) | Разница цен при заданных предпосылках замены |
| 5.2/2 | 262:6 | [Разбор](BookSpread.md) | [exact](BookSpreadTests.lean#L38) | Совместимость наблюдений с одной текущей ценой |
| 5.2/3 | 263:11 | [Разбор](BookSpread.md) | [repeated](BookPointLossPrice.lean#L31) | Запрет повторного включения статьи ценовой разницы с тем же идентификатором |
| 5.3/1 | 263:40 | [Разбор](BookRemedy.md) | [exact](BookRemedyProbe.lean#L30) | Совпадение результатов двух режимов в модели |
| 5.3/2 | 265:24 | [Разбор](BookRemedy.md) | [offset_settlement_bounded](../Obligations/PenaltyRecovery.lean#L230) | Зачётная неустойка при заданном ограничении |
| 5.4/1 | 266:7 | [Разбор](BookTriple.md) | [claims_result](DefaultInterestConsistency.lean#L288) | Проценты по проверяемой истории |
| 5.4/2 | 268:44 | [Разбор](BookTriple.md) | [interestAndUncoveredLoss](../Obligations/DefaultInterest.lean#L286) | Сумма процентов и непокрытых убытков |
| 5.4/3 | 269:28 | [Разбор](BookTriple.md) | [episode_partition](../Obligations/DefaultInterest.lean#L240) | Разбиение периода на эпизоды |
| 5.4/4 | 270:15 | [Разбор](BookTriple.md) | [penalty](BookTripleOrder.lean#L14) | Распределение в части неустойки при заданной очередности |
| 5.4/5 | 271:25 | [Разбор](BookTriple.md) | [compound](BookPointLossPrice.lean#L37) | Согласованное начисление на проценты при двух подтверждённых признаках |
| 5.4/6 | 272:32 | [Разбор](BookTriple.md) | [acceptedAwardMeetsFloor](../Obligations/InterestTerms.lean#L121) | Нижняя граница принятой судом суммы как условие расчёта |
| 5.5/1 | 273:17 | [Разбор](BookReleaseKind.md) | [Matter.improper_keeps](../Obligations/PerformanceAfterLiability.lean#L207) | Сохранение исполнения при ненадлежащем предоставлении |
| 5.5/2 | 273:39 | [Разбор](BookReleaseKind.md) | [Matter.total_satisfied](../Obligations/PerformanceAfterLiability.lean#L226) | Полное неисполнение при покрытой компенсации |
| 5.5/3 | 274:22 | [Разбор](BookReleaseKind.md) | [releaseEndsOriginalClaim](../Obligations/PerformanceAfterLiability.lean#L313) | Исключение первоначального требования после освобождения |
| 5.6/§ | 275:10 | [Разбор](BookRepair.md) | [gap](BookRepairRoute.lean#L21) | Разница двух расчётов после возврата средств в реконструкции |
| 5.7/§ | 277:3 | [Разбор](BookEarliest.md) | [exact](BookEarliestTests.lean#L32) | Очередность в заданной модели конкуренции |
| 5.8/1 | 279:15 | [Разбор](BookSecondary.md) | [position_result](SubsidiaryBalanceConsistency.lean#L42) | Сумма субсидиарного требования в заданной истории |
| 5.8/2 | 280:31 | [Разбор](BookSecondary.md) | [overlap](BookSecondaryTests.lean#L9) | Пересечение двух источников прямого удовлетворения |
| 5.8/3 | 281:29 | [Разбор](BookSecondary.md) | [notice](BookPointLossBack.lean#L30) | Влияние предупреждения на сумму регресса в примере |
| 5.8/4 | 283:5 | [Разбор](BookSecondary.md) | [independent](BookPointLossBack.lean#L38) | Специальный порядок без предварительного обращения в примере с долгом 100 |
| 5.9/1 | 283:30 | [Разбор](BookCeiling.md) | [amount_result](LiabilityCapConsistency.lean#L42) | Расчёт с учётом предела ответственности |
| 5.9/2 | 284:22 | [Разбор](BookCeiling.md) | [protectedAdvanceClause](../Obligations/LiabilityLimits.lean#L107) | Защита при заранее установленном ограничении |
| 5.10/1 | 286:7 | [Разбор](BookForce.md) | [care](BookPointLossFault.lean#L17) | Два необходимых и достаточных признака положительной оценки заботливости |
| 5.10/2 | 287:35 | [Разбор](BookForce.md) | [burden](BookPointLossFault.lean#L26) | Пример с незавершённым и завершённым исследованием доказательств |
| 5.10/3 | 288:21 | [Разбор](BookForce.md) | [businessCareAlone](../Obligations/Responsibility.lean#L218) | Недостаточность одной осмотрительности предпринимателя |
| 5.10/4 | 290:6 | [Разбор](BookForce.md) | [intent](BookPointLossFault.lean#L32) | Заранее установленное ограничение при умысле в примере с любым пределом |
| 5.11/§ | 291:10 | [Разбор](BookStaff.md) | [classified](BookStaffTests.lean#L28) | Результат проверки работника по трём входным признакам |
| 5.12/§ | 292:9 | [Разбор](BookDelegate.md) | [routing](BookDelegateTests.lean#L8) | Направление требования при заданной ответственности исполнителя |
| 5.13/1 | 292:42 | [Разбор](BookMitigate.md) | [power_and_amount](CreditorFaultConsistency.lean#L42) | Основание и размер снижения в проверяемой истории |
| 5.13/2 | 294:36 | [Разбор](BookMitigate.md) | [mandatory](BookMixedRiskTests.lean#L16) | Для одной статьи ущерба при доказанном общем вкладе и виновном поведении кредитора одинаковый судебный остаток и платёж дают одинаковое взыскание при вине должника и при предпринимательском риске |
| 5.14/1 | 295:21 | [Разбор](BookOverdue.md) | [no_delay_ground](../Obligations/DelayRemedies.lean#L210) | Предпосылки обращения к последствиям просрочки |
| 5.14/2 | 296:31 | [Разбор](BookOverdue.md) | [premature](BookPointLossFault.lean#L40) | Отказ с эффектом до начала просрочки |
| 5.14/3 | 297:32 | [Разбор](BookOverdue.md) | [period_balance](MutualDelayConsistency.lean#L31) | Влияние препятствия на отказ по частям исполнения |
| 5.15/1 | 298:29 | [Разбор](BookBarrier.md) | [exactInterval](BookBarrierTests.lean#L7) | Границы периода препятствия |
| 5.15/2 | 300:15 | [Разбор](BookBarrier.md) | [wrongSide](BookPointLossFault.lean#L47) | Исключение неверного ответчика из расчёта убытков |
| 5.15/3 | 301:31 | [Разбор](BookBarrier.md) | [period_balance](MutualDelayConsistency.lean#L31) | Начисления при перекрытии периодов в примере |
| 5.16/1 | 302:22 | [Разбор](BookIndemnify.md) | [contrast](BookIndemnifyTests.lean#L37) | Размер возмещения при неполных сведениях о потере |
| 5.16/2 | 305:28 | [Разбор](BookIndemnify.md) | [noOrder](BookPointLossBack.lean#L53) | Без судебной корректировки сохраняется расчёт по договору |
| 5.16/3 | 306:31 | [Разбор](BookIndemnify.md) | [autonomousClause](../Obligations/Indemnity.lean#L160) | Независимость условия от судьбы основного договора |
| 5.16/4 | 307:31 | [Разбор](BookIndemnify.md) | [third](BookPointLossBack.lean#L60) | Исключение самих участников соглашения из роли третьего лица |
| 5.16/5 | 308:36 | [Разбор](BookIndemnify.md) | [individual](BookPointLossBack.lean#L49) | Сопоставление четырёх видов договоров с участием гражданина в примере |
| 6.1/1 | 310:23 | [Разбор](BookExtents.md) | [exactRange](BookExtentsTests.lean#L12) | Допустимый объём прекращения с учётом делимости |
| 6.1/2 | 311:20 | [Разбор](BookExtents.md) | [noRecord](BookPointLossEnd.lean#L23) | Отсутствие записи при несовпадении договора, действия или отсутствии даты эффекта |
| 6.1/3 | 311:43 | [Разбор](BookExtents.md) | [before](BookPointLossEnd.lean#L30) | Отсутствие дополнительного требования до даты его возникновения |
| 6.2/1 | 312:43 | [Разбор](BookPaper.md) | [remainingClaim_after_credit](PaymentDischargeConsistency.lean#L37) | Требование остатка после зачисления |
| 6.2/2 | 313:18 | [Разбор](BookPaper.md) | [attainable](BookPaperTests.lean#L9) | Диапазон остатков в зависимости от оспоренной части |
| 6.3/§ | 315:28 | [Разбор](BookAccord.md) | [laterDate](BookAccordTests.lean#L13) | Два события при предоставлении отступного |
| 6.4/§ | 316:29 | [Разбор](BookOffset.md) | [maximal](BookOffsetTests.lean#L9) | Максимальный зачёт при заданном пределе заявления |
| 6.5/§ | 319:10 | [Разбор](BookProhibit.md) | [veto](BookProhibitTests.lean#L14) | Один установленный запрет при фиксированных требованиях |
| 6.6/§ | 320:23 | [Разбор](BookAssigned.md) | [boundaryCase](BookAssignedTests.lean#L16) | Совпадение момента возникновения основания с уведомлением |
| 6.7/§ | 322:12 | [Разбор](BookUnion.md) | [same](BookUnionTests.lean#L9) | Совпадение двух ранее разных сторон после замены |
| 6.8/1 | 323:20 | [Разбор](BookRenew.md) | [Deed.apply_certified](../Obligations/Novation.lean#L231) | Результат применения проверенного соглашения |
| 6.8/2 | 324:25 | [Разбор](BookRenew.md) | [thirdPartyWithoutConsent](../Obligations/Novation.lean#L120) | Обеспечение третьего лица без согласия |
| 6.9/1 | 325:20 | [Разбор](BookForgive.md) | [infringedRightsPreventRelease](../Obligations/Forgiveness.lean#L39) | Нарушение прав иных лиц |
| 6.9/2 | 326:22 | [Разбор](BookForgive.md) | [reevaluation](ForgivenessConsentConsistency.lean#L36) | Повторная оценка согласия по истории |
| 6.10/1 | 327:37 | [Разбор](BookImpossible.md) | [alternatives](BookImpossibleTests.lean#L14) | Альтернативы исполнения при неполных сведениях |
| 6.10/2 | 329:8 | [Разбор](BookImpossible.md) | [risk](BookPointLossEnd.lean#L47) | Влияние вины кредитора в примере с гибелью вещи |
| 6.11/1 | 329:39 | [Разбор](BookEdict.md) | [legal_alternative](../Obligations/PublicAct.lean#L113) | Сохранение возможности законного исполнения |
| 6.11/2 | 331:9 | [Разбор](BookEdict.md) | [retained](BookPointLossEnd.lean#L57) | Сохранение долга при неправомерном поведении должника и пробел при неизвестности в примере |
| 6.11/3 | 332:4 | [Разбор](BookEdict.md) | [lifted](BookEdictTests.lean#L16) | Отпадение запрета при заданных обстоятельствах |
| 6.12/1 | 333:5 | [Разбор](BookMortal.md) | [dual](BookMortalTests.lean#L12) | Личные основания прекращения на стороне должника |
| 6.12/2 | 333:34 | [Разбор](BookMortal.md) | [flip](BookMortalTests.lean#L10) | Сопоставление личных оснований на обеих сторонах |
| 6.13/§ | 334:14 | [Разбор](BookWindup.md) | [shared](BookWindupTests.lean#L22) | Сопоставление ликвидации и исключения при заданном дополнительном признаке |
